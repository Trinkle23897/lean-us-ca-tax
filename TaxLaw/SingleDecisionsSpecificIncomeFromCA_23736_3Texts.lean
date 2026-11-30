import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SingleDecisionsSpecificIncomeFromCA_23736_3Law
open Lean

inductive Code where
  | byCA_23736_3
  | byCA_23736_4
  | byCA_23741
  | byCA_19512
  | byCA_19516
  | byCA_19778
  | byCA_182
  | byCA_183
  | byCA_195_102
  | byCA_195_105
  | byCA_195_108
  | byCA_195_111
  | byCA_195_117
  | byCA_195_121
  | byCA_195_124
  | byCA_195_129
  | byCA_195_132
  | byCA_195_135
  | byCA_195_138
  | byCA_195_141
  | byCA_195_144
  | byCA_195_165
  | byCA_195_168
  | byCA_195_171
  | byCA_195_177
  | byCA_195_2
  | byCA_195_3
  | byCA_195_4
  | byCA_195_5
  | byCA_195_6
  | byCA_195_71
  | byCA_195_72
  | byCA_195_73
  | byCA_195_77
  | byCA_195_78
  | byCA_195_79
  | byCA_195_7
  | byCA_195_80
  | byCA_195_81
  | byCA_195_82
  | byCA_195_83
  | byCA_195_84
  | byCA_195_85
  | byCA_195_86
  | byCA_195_87
  | byCA_195_88
  | byCA_195_89
  | byCA_195_90
  | byCA_195_91
  | byCA_195_93
  | byCA_195_96
  | byCA_195_99
  | byCA_196_1
  | byCA_196_2
  | byCA_196_3
  | byCA_196_5
  | byCA_196_61
  | byCA_196_62
  | byCA_196_63
  | byCA_196_65
  | byCA_196_66
  | byCA_196_67
  | byCA_196_7
  | byCA_196_8
  | byCA_196_91
  | byCA_196_92
  | byCA_196_94
  | byCA_196_95
  | byCA_196_96
  | byCA_196_97
  | byCA_196_98
  | byCA_196_99
  | byCA_196_9
  | byCA_198_1
  | byCA_100_2
  | byCA_100_4
  | byCA_95_4
  | byCA_96_19
  | byCA_96_24
  | byCA_96_25
  | byCA_96_27
  | byCA_96_52
  | byCA_96_7
  | byCA_96_81
  | byCA_97_22
  | byCA_97_32
  | byCA_97_35
  | byCA_97_401
  | byCA_97_75
  | byCA_97_77
  | byCA_98_03
  | byUS_9834
  | byCA_12001
  | byCA_12071
  | byCA_12072
  | byCA_12075
  | byCA_12076
  | byCA_12077
  | byCA_12078
  | byCA_12101
  | byCA_12102
  | byCA_12105
  | byCA_12106
  | byCA_12221
  | byCA_12222
  | byCA_12232
  | byCA_12240
  | byCA_12241
  | byCA_12259
  | byCA_12411
  | byCA_12424
  | byCA_12435
  | byCA_12682
  | byCA_12802
  | byCA_12803
  | byCA_12978
  | byCA_13103
  | byCA_13104
  | byCA_13151
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .byCA_23736_3 => "23736.3"
  | .byCA_23736_4 => "23736.4"
  | .byCA_23741 => "23741"
  | .byCA_19512 => "19512"
  | .byCA_19516 => "19516"
  | .byCA_19778 => "19778"
  | .byCA_182 => "182"
  | .byCA_183 => "183"
  | .byCA_195_102 => "195.102"
  | .byCA_195_105 => "195.105"
  | .byCA_195_108 => "195.108"
  | .byCA_195_111 => "195.111"
  | .byCA_195_117 => "195.117"
  | .byCA_195_121 => "195.121"
  | .byCA_195_124 => "195.124"
  | .byCA_195_129 => "195.129"
  | .byCA_195_132 => "195.132"
  | .byCA_195_135 => "195.135"
  | .byCA_195_138 => "195.138"
  | .byCA_195_141 => "195.141"
  | .byCA_195_144 => "195.144"
  | .byCA_195_165 => "195.165"
  | .byCA_195_168 => "195.168"
  | .byCA_195_171 => "195.171"
  | .byCA_195_177 => "195.177"
  | .byCA_195_2 => "195.2"
  | .byCA_195_3 => "195.3"
  | .byCA_195_4 => "195.4"
  | .byCA_195_5 => "195.5"
  | .byCA_195_6 => "195.6"
  | .byCA_195_71 => "195.71"
  | .byCA_195_72 => "195.72"
  | .byCA_195_73 => "195.73"
  | .byCA_195_77 => "195.77"
  | .byCA_195_78 => "195.78"
  | .byCA_195_79 => "195.79"
  | .byCA_195_7 => "195.7"
  | .byCA_195_80 => "195.80"
  | .byCA_195_81 => "195.81"
  | .byCA_195_82 => "195.82"
  | .byCA_195_83 => "195.83"
  | .byCA_195_84 => "195.84"
  | .byCA_195_85 => "195.85"
  | .byCA_195_86 => "195.86"
  | .byCA_195_87 => "195.87"
  | .byCA_195_88 => "195.88"
  | .byCA_195_89 => "195.89"
  | .byCA_195_90 => "195.90"
  | .byCA_195_91 => "195.91"
  | .byCA_195_93 => "195.93"
  | .byCA_195_96 => "195.96"
  | .byCA_195_99 => "195.99"
  | .byCA_196_1 => "196.1"
  | .byCA_196_2 => "196.2"
  | .byCA_196_3 => "196.3"
  | .byCA_196_5 => "196.5"
  | .byCA_196_61 => "196.61"
  | .byCA_196_62 => "196.62"
  | .byCA_196_63 => "196.63"
  | .byCA_196_65 => "196.65"
  | .byCA_196_66 => "196.66"
  | .byCA_196_67 => "196.67"
  | .byCA_196_7 => "196.7"
  | .byCA_196_8 => "196.8"
  | .byCA_196_91 => "196.91"
  | .byCA_196_92 => "196.92"
  | .byCA_196_94 => "196.94"
  | .byCA_196_95 => "196.95"
  | .byCA_196_96 => "196.96"
  | .byCA_196_97 => "196.97"
  | .byCA_196_98 => "196.98"
  | .byCA_196_99 => "196.99"
  | .byCA_196_9 => "196.9"
  | .byCA_198_1 => "198.1"
  | .byCA_100_2 => "100.2"
  | .byCA_100_4 => "100.4"
  | .byCA_95_4 => "95.4"
  | .byCA_96_19 => "96.19"
  | .byCA_96_24 => "96.24"
  | .byCA_96_25 => "96.25"
  | .byCA_96_27 => "96.27"
  | .byCA_96_52 => "96.52"
  | .byCA_96_7 => "96.7"
  | .byCA_96_81 => "96.81"
  | .byCA_97_22 => "97.22"
  | .byCA_97_32 => "97.32"
  | .byCA_97_35 => "97.35"
  | .byCA_97_401 => "97.401"
  | .byCA_97_75 => "97.75"
  | .byCA_97_77 => "97.77"
  | .byCA_98_03 => "98.03"
  | .byUS_9834 => "US:9834"
  | .byCA_12001 => "12001"
  | .byCA_12071 => "12071"
  | .byCA_12072 => "12072"
  | .byCA_12075 => "12075"
  | .byCA_12076 => "12076"
  | .byCA_12077 => "12077"
  | .byCA_12078 => "12078"
  | .byCA_12101 => "12101"
  | .byCA_12102 => "12102"
  | .byCA_12105 => "12105"
  | .byCA_12106 => "12106"
  | .byCA_12221 => "12221"
  | .byCA_12222 => "12222"
  | .byCA_12232 => "12232"
  | .byCA_12240 => "12240"
  | .byCA_12241 => "12241"
  | .byCA_12259 => "12259"
  | .byCA_12411 => "12411"
  | .byCA_12424 => "12424"
  | .byCA_12435 => "12435"
  | .byCA_12682 => "12682"
  | .byCA_12802 => "12802"
  | .byCA_12803 => "12803"
  | .byCA_12978 => "12978"
  | .byCA_13103 => "13103"
  | .byCA_13104 => "13104"
  | .byCA_13151 => "13151"

def Code.words : Code → List String
  -- CA:23736.3@RTC23736.3.200086298
  | .byCA_23736_3 =>
    ["An organization described in Section 23701n or Section 23701d, except as specified in Section 23736, shall be denied exemption under Section 23736.2 only for taxable years subsequent to the taxable years during which it is notified by the Franchise Tax Board that it has engaged in a prohibited transaction, unless such organization entered into such prohibited transaction with the purpose of diverting corpus or income of the organization from its exempt purposes, and such transaction involved a substantial part of the corpus or income of such organization."]
  -- CA:23736.4@RTC23736.4.200086299
  | .byCA_23736_4 =>
    ["Any organization denied exemption under Section 23701d or Section 23701n by reason of the provisions of Section 23736.2 with respect to any taxable year following the taxable year in which notice of denial of exemption was received, may, under regulations prescribed by the Franchise Tax Board, file claim for exemption, and if the Franchise Tax Board pursuant to such regulations, is satisfied that such organizations will not knowingly again engage in a prohibited transaction, such organization shall be exempt with respect to taxable years subsequent to the year in which such claim is filed."]
  -- CA:23741@RTC23741.19813411
  | .byCA_23741 =>
    ["Notwithstanding any other provision in this part, in the case of a church exempt from taxes imposed under this part pursuant to Article 1 (commencing with Section 23701) of Chapter 4, any rental income received, directly or indirectly, from another church exempt from taxes imposed under this part pursuant to Article 1 (commencing with Section 23701) of Chapter 4 for rental of exempt function church property is exempt from any tax imposed by this part."]
  -- CA:19512@RTC19512.19933126
  | .byCA_19512 =>
    ["Any person acting in a fiduciary capacity shall assume the duties and, upon giving notice to the Franchise Tax Board, shall assume the rights and privileges of the taxpayers in respect of any tax, additions to tax, penalties, and interest imposed by Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part except as otherwise specifically provided, until he or she gives notice that his or her fiduciary has terminated. He or she shall give notice under this section pursuant to rules and regulations prescribed by the Franchise Tax Board."]
  -- CA:19516@RTC19516.19933126
  | .byCA_19516 =>
    ["Every fiduciary who pays in whole or in part any claim, other than claims for taxes, expenses of administration, funeral expenses, expenses of last illness, family allowance, or wage claims as defined in Section 11402 of the Probate Code, against the person, estate, or trust for whom or for which the fiduciary acts, or who makes any distribution of the assets of the person, estate, or trust, before satisfaction and payment of taxes, interest, and penalties, except penalties due from a decedent, which are imposed by Part 10 (commencing with Section 17001) or this part on the person, estate, or trust for whom or for which the fiduciary acts, or which constitute a claim against the person, estate, or trust, or which are a lien or charge on or against the assets of the person, estate, or trust, is personally liable to the state for the taxes, interest, and penalties to the extent of the payments and distributions."]
  -- CA:19778@RTC19778.200365613
  | .byCA_19778 =>
    ["For any amended return filed after April 15, 2004, and before the taxpayer is contacted by the Internal Revenue Service or the Franchise Tax Board regarding a potentially abusive tax shelter, then, for taxable years beginning after December 31, 1998, with respect to any understatement of tax related to using reportable transactions as defined in Section 18407, as added by the act adding this section, the taxpayer is subject to interest as provided under Section 19101 but at a rate of 150 percent of the adjusted annual rate established under Section 19521."]
  -- CA:182@RTC182.198611103
  | .byCA_182 =>
    ["On or before May 31, 1986, the tax collector of an eligible county shall certify to the Director of Finance the total amount of the second installment of property taxes on the regular secured roll for the 1985–86 fiscal year which are not paid by 5 p.m. on April 10, 1986, and which are delinquent, less the total amount of payments of that second installment received between April 10, 1986, and the date of the tax collector’s certification, and the delinquency percentage rate for property taxes on the regular secured roll for the 1982–83, 1983–84, and 1984–85 fiscal years."]
  -- CA:183@RTC183.1986163
  | .byCA_183 =>
    ["If the tax collector of an eligible county has certified to the Director of Finance the information specified in Section 182, the Director of Finance shall determine an amount for payment to the county which is equal to the amount of the second installment of property taxes on the regular secured roll for the 1985–86 fiscal year which is not paid by 5 p.m. on April 10, 1986, less a percentage of that amount which is equal to the average delinquency rate for property taxes on the regular secured roll for the immediately preceding three fiscal years. The Director of Finance shall certify the amount so determined to the Controller for allocation to the county. Upon receipt of certification by the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:195.102@RTC195.102.20068963
  | .byCA_195_102 =>
    ["After the county auditor of an eligible county, as described in Section 195.101, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.105@RTC195.105.20068973
  | .byCA_195_105 =>
    ["After the county auditor of an eligible county, as described in Section 195.104, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.108@RTC195.108.20072242
  | .byCA_195_108 =>
    ["After the county auditor of the eligible county, as described in Section 195.107, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.111@RTC195.111.20072222
  | .byCA_195_111 =>
    ["After the county auditor of an eligible county, as described in Section 195.110, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.117@RTC195.117.20072232
  | .byCA_195_117 =>
    ["After the county auditor of an eligible county, as described in Section 195.116, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.121@RTC195.121.20072245
  | .byCA_195_121 =>
    ["After the county auditor of the eligible county, as described in Section 195.120, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.124@RTC195.124.20072248
  | .byCA_195_124 =>
    ["After the county auditor of the eligible county, as described in Section 195.123, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.129@RTC195.129.20083864
  | .byCA_195_129 =>
    ["After the county auditor of the eligible county, as described in Section 195.128, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.132@RTC195.132.20083867
  | .byCA_195_132 =>
    ["After the county auditor of the eligible county, as described in Section 195.131, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.135@RTC195.135.200838610
  | .byCA_195_135 =>
    ["After the county auditor of the eligible county, as described in Section 195.134, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.138@RTC195.138.200838613
  | .byCA_195_138 =>
    ["After the county auditor of the eligible county, as described in Section 195.137, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.141@RTC195.141.200838616
  | .byCA_195_141 =>
    ["After the county auditor of an eligible county, as described in Section 195.140, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.144@RTC195.144.200838619
  | .byCA_195_144 =>
    ["After the county auditor of the eligible county, as described in Section 195.143, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.165@RTC195.165.20104492
  | .byCA_195_165 =>
    ["After the county auditor of the eligible county, as described in Section 195.164, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.168@RTC195.168.20104472
  | .byCA_195_168 =>
    ["After the county auditor of the eligible county, as described in Section 195.167, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.171@RTC195.171.20104613
  | .byCA_195_171 =>
    ["After the county auditor of the eligible county, as described in Section 195.170, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.177@RTC195.177.201022
  | .byCA_195_177 =>
    ["After the county auditor of the County of San Mateo has made the applicable certification to the Director of Finance pursuant to Section 195.176, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.2@RTC195.2.1992191
  | .byCA_195_2 =>
    ["In the 1991–92 fiscal year or as soon as possible thereafter during the 1992–93 fiscal year, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of the floods that occurred in California in February 1992, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for that fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts), county offices of education, and community college districts."]
  -- CA:195.3@RTC195.3.1992192
  | .byCA_195_3 =>
    ["After the county auditor of an eligible county described in Section 195.2 has made the applicable certification to the Director of Finance pursuant to Section 195.2, the director shall, within 30 days and after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:195.4@RTC195.4.1992193
  | .byCA_195_4 =>
    ["On or before December 31, 1992, each eligible county described in Section 195.2 shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.3, less the actual amount of its property tax revenue lost in the immediately preceding fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid districts), county offices of education, and community college districts. If the amount computed pursuant to this section for an eligible county is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:195.5@RTC195.5.1992201
  | .byCA_195_5 =>
    ["In the 1991–92 fiscal year or as soon as possible thereafter, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of the earthquakes that occurred in California in April 1992, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 1992–93 fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts), county offices of education, and community college districts. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.6@RTC195.6.1992202
  | .byCA_195_6 =>
    ["After the county auditor of an eligible county described in Section 195.5 has made the applicable certification to the Director of Finance pursuant to Section 195.5, the director shall, within 30 days and after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:195.71@RTC195.71.1994171
  | .byCA_195_71 =>
    ["In the 1993–94 fiscal year, or as soon as possible thereafter, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of earthquake, aftershock, or any other related casualty that occurred in the Counties of Los Angeles, Orange, and Ventura, on or after January 17 in 1994, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for that fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.72@RTC195.72.1994172
  | .byCA_195_72 =>
    ["After the county auditor of an eligible county, as described in Section 195.71, has made the applicable certification to the Director of Finance pursuant to Section 195.71, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:195.73@RTC195.73.1995101
  | .byCA_195_73 =>
    ["On or before December 31, 1995, each eligible county, as described in Section 195.71, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.71, less the actual amount of its property tax revenue lost in the 1993–94 fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the 1993–94 fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.72, the Controller shall allocate the amount of that excess to that eligible county. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.77@RTC195.77.199731
  | .byCA_195_77 =>
    ["In the 1996–97 fiscal year, or as soon as possible thereafter, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of storm, flooding, or any other related casualty that occurred in that county during December 1996 or January 1997, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 1996–97 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.78@RTC195.78.199732
  | .byCA_195_78 =>
    ["After the county auditor of an eligible county, as described in Section 195.77, has made the applicable certification to the Director of Finance pursuant to that same section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:195.79@RTC195.79.199733
  | .byCA_195_79 =>
    ["On or before July 1, 1998, each eligible county, as described in Section 195.77, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.78, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.77 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.78, the Controller shall allocate the amount of that excess to that eligible county. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.7@RTC195.7.1992203
  | .byCA_195_7 =>
    ["On or before December 31, 1993, each eligible county described in Section 195.5 shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.6, less the actual amount of its property tax revenue lost in the 1992–93 fiscal year on the regular secured roll and on the supplemental roll, with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts), county offices of education, and community college districts. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution. If the amount computed pursuant to this section for an eligible county is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:195.80@RTC195.80.19987491
  | .byCA_195_80 =>
    ["In the 1997–98 fiscal year, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of storm, flooding, or any other related casualty that occurred in that county during February 1998, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 1997–98 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.81@RTC195.81.19987492
  | .byCA_195_81 =>
    ["After the county auditor of an eligible county, as described in Section 195.80, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:195.82@RTC195.82.19987493
  | .byCA_195_82 =>
    ["On or before June 30, 1999, each eligible county, as described in Section 195.80, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.81, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.80 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.81, the Controller shall allocate the amount of that excess to that eligible county. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.83@RTC195.83.19991651
  | .byCA_195_83 =>
    ["In the 1998–99 fiscal year, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of a freeze or any other related casualty that occurred in that county during the winter of 1998–99, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 1998–99 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.84@RTC195.84.19991652
  | .byCA_195_84 =>
    ["After the county auditor of an eligible county, as described in Section 195.83, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:195.85@RTC195.85.19991653
  | .byCA_195_85 =>
    ["On or before June 30, 2000, each eligible county, as described in Section 195.83, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.84, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.83 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.84, the Controller shall allocate the amount of that excess to that eligible county. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.86@RTC195.86.20011581
  | .byCA_195_86 =>
    ["By September 30, 2001, the auditor of the County of Napa, which was the subject of the Governor’s Proclamation of a state of emergency for the earthquake occurring in September 2000, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2000–01 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.87@RTC195.87.20011582
  | .byCA_195_87 =>
    ["After the county auditor of an eligible county, as described in Section 195.86, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:195.88@RTC195.88.20011583
  | .byCA_195_88 =>
    ["On or before June 30, 2002, each eligible county, as described in Section 195.86, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.87, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.86 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.87, the Controller shall allocate the amount of that excess to that eligible county. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.89@RTC195.89.20047722
  | .byCA_195_89 =>
    ["By September 30, 2004, the auditors of the Counties of Los Angeles, Riverside, San Bernardino, San Diego, San Luis Obispo, Santa Barbara, and Ventura, which were the subject of the Governor’s Proclamation of a state of emergency for the fires occurring in October and November 2003, for the mudslides occurring in San Bernardino County as a result of those fires, and for the earthquake that occurred in December 2003 in San Luis Obispo County and Santa Barbara County, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2003–04 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.90@RTC195.90.20047723
  | .byCA_195_90 =>
    ["After the county auditor of an eligible county, as described in Section 195.89, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.91@RTC195.91.20047724
  | .byCA_195_91 =>
    ["On or before June 30, 2005, each eligible county, as described in Section 195.89, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.90, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.89 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.90, the Controller shall allocate the amount of that excess to that eligible county. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.93@RTC195.93.20056233
  | .byCA_195_93 =>
    ["After the county auditor of an eligible county, as described in Section 195.92, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.96@RTC195.96.20056242
  | .byCA_195_96 =>
    ["After the Auditor of Shasta County has made the applicable certification to the Director of Finance pursuant to Section 195.95, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.99@RTC195.99.20056223
  | .byCA_195_99 =>
    ["After the county auditor of an eligible county, as described in Section 195.98, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:196.1@RTC196.1.1992172
  | .byCA_196_1 =>
    ["In the 1991–92 fiscal year or as soon as possible thereafter, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of the riots that occurred in California during April and May 1992, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on the regular secured roll and the supplemental roll for the 1992–93 fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts), county offices of education, and community college districts. For purposes of this section, “basic state aid school district” means a school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.2@RTC196.2.1992173
  | .byCA_196_2 =>
    ["After the county auditor of an eligible county described in Section 196.1 has made the applicable certification to the Director of Finance pursuant to Section 196.1, the director shall, within 30 days and after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:196.3@RTC196.3.1992174
  | .byCA_196_3 =>
    ["On or before December 31, 1993, each eligible county described in Section 196.1 shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.2, less the actual amount of its property tax revenue lost on the regular secured roll and the supplemental roll for the 1992–93 fiscal year, with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts), county offices of education, and community college districts. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution. If the amount computed pursuant to this section for an eligible county is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:196.5@RTC196.5.1992153
  | .byCA_196_5 =>
    ["After the county auditor of an eligible county, as described in Section 196.4, has made the applicable certification to the Director of Finance pursuant to Section 196.4, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:196.61@RTC196.61.19939791
  | .byCA_196_61 =>
    ["In the 1992–93 fiscal year, or as soon as possible thereafter, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of storm, flooding, or any other related casualty that occurred in the Counties of Alpine, Contra Costa, Fresno, Humboldt, Imperial, Lassen, Los Angeles, Madera, Mendocino, Modoc, Monterey, Napa, Orange, Plumas, Riverside, San Bernardino, San Diego, Santa Barbara, Sierra, Siskiyou, Sonoma, Tehama, Trinity, and Tulare, and the City of Fillmore in January 1993, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for that fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts), county offices of education, and community college districts. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.62@RTC196.62.19939792
  | .byCA_196_62 =>
    ["After the county auditor of an eligible county, as described in Section 196.61, has made the applicable certification to the Director of Finance pursuant to Section 196.61, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:196.63@RTC196.63.19939793
  | .byCA_196_63 =>
    ["On or before December 31, 1993, each eligible county, as described in Section 196.61, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.61, less the actual amount of its property tax revenue lost in the immediately preceding fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts), county offices of education, and community college districts. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution. If the amount computed pursuant to this subdivision for an eligible county described in this subdivision is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:196.65@RTC196.65.19925941
  | .byCA_196_65 =>
    ["In the 1992–93 fiscal year, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of the Fountain Fire that occurred in the County of Shasta or as a result of either of the fires that occurred in the Counties of Calaveras and Trinity in August 1992, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for that fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts), county offices of education, and community college districts. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.66@RTC196.66.19925942
  | .byCA_196_66 =>
    ["After the county auditor of an eligible county, as described in Section 196.65, has made the applicable certification to the Director of Finance pursuant to Section 196.65, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:196.67@RTC196.67.19925943
  | .byCA_196_67 =>
    ["On or before December 31, 1993, each eligible county, as described in Section 196.65, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.65, less the actual amount of its property tax revenue lost in the immediately preceding fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state and school districts), county offices of education, and community college districts. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution. If the amount computed pursuant to this subdivision for an eligible county described in this subdivision is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:196.7@RTC196.7.1992241
  | .byCA_196_7 =>
    ["In the 1992–93 fiscal year, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of the earthquakes that occurred in the County of San Bernardino in June and July of 1992, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for that fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts), county offices of education, and community college districts."]
  -- CA:196.8@RTC196.8.1992242
  | .byCA_196_8 =>
    ["After the county auditor of an eligible county, as described in Section 196.7, has made the applicable certification to the Director of Finance pursuant to Section 196.7, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:196.91@RTC196.91.199551
  | .byCA_196_91 =>
    ["In the 1994–95 fiscal year, or as soon as possible thereafter, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of storm, flooding, or any other related casualty that occurred in the county in 1995, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for that fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.92@RTC196.92.199552
  | .byCA_196_92 =>
    ["After the county auditor of an eligible county, as described in Section 196.91, has made the applicable certification to the Director of Finance pursuant to Section 196.91, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:196.94@RTC196.94.1994333
  | .byCA_196_94 =>
    ["In the 1993–94 fiscal year, or as soon as possible thereafter, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of fire or any other related casualty that occurred in the County of Los Angeles, Orange, Riverside, San Bernardino, San Diego, or Ventura, during October or November of 1993, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for that fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.95@RTC196.95.1994334
  | .byCA_196_95 =>
    ["After the county auditor of an eligible county, as described in Section 196.94, has made the applicable certification to the Director of Finance pursuant to Section 196.94, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:196.96@RTC196.96.1995102
  | .byCA_196_96 =>
    ["On or before December 31, 1995, each eligible county, as described in Section 196.94, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.94, less the actual amount of its property tax revenue lost in the 1993–94 fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the 1993–94 fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 196.95, the Controller shall allocate the amount of that excess to that eligible county. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.97@RTC196.97.199412451
  | .byCA_196_97 =>
    ["In the 1994–95 fiscal year, or as soon as possible thereafter, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of fire or any other related casualty that occurred in the County of San Luis Obispo during August of 1994, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for that fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.98@RTC196.98.199412452
  | .byCA_196_98 =>
    ["After the county auditor of an eligible county, as described in Section 196.97, has made the applicable certification to the Director of Finance pursuant to Section 196.97, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:196.99@RTC196.99.199412453
  | .byCA_196_99 =>
    ["On or before December 31, 1995, each eligible county, as described in Section 196.97, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.97, less the actual amount of its property tax revenue lost in the immediately preceding fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 196.98, the Controller shall allocate the amount of that excess to that eligible county. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.9@RTC196.9.1992243
  | .byCA_196_9 =>
    ["On or before December 31, 1993, each eligible county, as described in Section 196.7, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.7, less the actual amount of its property tax revenue lost in the 1992–93 fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts), county offices of education, and community college districts. If the amount computed pursuant to this section for an eligible county described in this section is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:198.1@RTC198.1.19891612
  | .byCA_198_1 =>
    ["Any eligible county may adopt an ordinance providing for the temporary postponement of the April 10, 1990, installment of taxes on property on the regular secured roll for the 1989–90 fiscal year until December 10, 1990, and, notwithstanding any other provision of this chapter, the further postponement of the December 10, 1989, installment of taxes on property on the regular secured roll for the 1988–89 fiscal year until December 10, 1990. The state shall provide no reimbursement payments to local jurisdictions for the postponement of property taxes pursuant to this section."]
  -- CA:100.2@RTC100.2.199411673
  | .byCA_100_2 =>
    ["Supplemental property tax revenues for 1985–86 and each year thereafter, generated by Sections 75 to 75.80, inclusive, shall be apportioned using the property tax apportionment factors for the current year."]
  -- CA:100.4@RTC100.4.20006113
  | .byCA_100_4 =>
    ["Notwithstanding any other provision of law, the allocations and apportionments made in a County of the Eighteenth Class of revenues generated by Sections 75 to 75.80, inclusive, for fiscal years to the 1999–2000 fiscal year, inclusive, are deemed to be correct."]
  -- CA:95.4@RTC95.4.199411673
  | .byCA_95_4 =>
    ["Amounts invoiced pursuant to subdivision (b) of Section 95.2 or its predecessor shall not include the amount of any costs incurred by the county auditor pursuant to Section 33672.5 of the Health and Safety Code."]
  -- CA:96.19@RTC96.19.20006041
  | .byCA_96_19 =>
    ["Notwithstanding any other provision of law, the property tax apportionment factors applied in allocating property tax revenues in the County of Riverside for each fiscal year to the 1999–2000 fiscal year, inclusive, are deemed to be correct. However, for the 2000–01 fiscal year and each fiscal year thereafter, property tax apportionment factors applied in allocating property tax revenues in the County of Riverside shall be determined on the basis of property tax apportionment factors for prior fiscal years that have been fully corrected and adjusted, pursuant to the review and recommendation of the Controller, as would be required in the absence of the preceding sentence."]
  -- CA:96.24@RTC96.24.201532525
  | .byCA_96_24 =>
    ["Notwithstanding any other law, the property tax apportionment factors applied in allocating property tax revenues in the County of San Benito for each fiscal year through the 2000–01 fiscal year, inclusive, are deemed to be correct. Notwithstanding the audit time limits specified in paragraph (3) of subdivision (c) of Section 96.1, the county auditor shall make the allocation adjustments identified in the State Controller’s audit of the County of San Benito for the 2001–02 fiscal year pursuant to the other provisions of paragraph (3) of subdivision (c) of Section 96.1. For the 2002–03 fiscal year and each fiscal year thereafter, property tax apportionment factors applied in allocating property tax revenues in the County of San Benito shall be determined on the basis of property tax apportionment factors for prior fiscal years that have been fully corrected and adjusted, pursuant to the review and recommendation of the Controller, as would be required in the absence of the preceding sentences."]
  -- CA:96.25@RTC96.25.19951791
  | .byCA_96_25 =>
    ["Notwithstanding any other provision of law, the property tax apportionment factors applied in allocating property tax revenues in the County of Plumas for each fiscal year through the 1993–94 fiscal year shall be deemed correct. However, commencing with the 1994–95 fiscal year, property tax apportionment factors applied in allocating property tax revenue in the County of Plumas shall be determined on the basis of apportionment factors for prior fiscal years that have been corrected or adjusted as would be required in the absence of the preceding sentence."]
  -- CA:96.27@RTC96.27.19995671
  | .byCA_96_27 =>
    ["Notwithstanding any other provision of law, the property tax apportionment factors applied in allocating property tax revenues in the County of Santa Clara for the Santa Clara County Central Fire Protection District for each fiscal year from the 1988–89 fiscal year through the 1996–97 fiscal year shall be deemed correct, except to the extent that those apportionment factors reflect any calculation errors made in implementing Article 3 (commencing with Section 97). However, commencing with the 1997–98 fiscal year, property tax apportionment factors applied in allocating property tax revenue in the County of Santa Clara shall be determined on the basis of property tax apportionment factors for prior fiscal years that have been fully corrected or adjusted as would be required in the absence of the preceding sentence."]
  -- CA:96.52@RTC96.52.19995672
  | .byCA_96_52 =>
    ["Notwithstanding any other provision of law, the property tax apportionment factors applied in allocating property tax revenues in the County of Santa Barbara for the Carpinteria-Summerland Fire Protection District, the Montecito Fire Protection District, and the Orcutt Fire Protection District for the 1993–94 fiscal year through and including the 1996–97 fiscal year shall be deemed correct. However, commencing with the 1997–98 fiscal year, property tax apportionment factors applied in allocating property tax revenue for these fire protection districts in the County of Santa Barbara shall be determined on the basis of apportionment factors for prior fiscal years that have been corrected or adjusted as would be required in the absence of the preceding sentence."]
  -- CA:96.7@RTC96.7.199411673
  | .byCA_96_7 =>
    ["In the case of any county taking over the responsibilities of an independent local health special district created pursuant to Chapter 6 (commencing with Section 880) of Part 2 of Division 1 of the Health and Safety Code, as enacted by Chapter 60 of the Statutes of 1939, for purposes of computations pursuant to this chapter, the amount of state assistance payments with respect to that county shall be increased by five hundred four thousand nine hundred fifty-seven dollars ($504,957)."]
  -- CA:96.81@RTC96.81.200421119
  | .byCA_96_81 =>
    ["Notwithstanding any other provision of law, the property tax apportionment factors applied in allocating property tax revenues in a county for which a Controller’s audit conducted under Section 12468 of the Government Code between July 1, 1993, and June 30, 2001, determined that an allocation method was required to be adjusted and a reallocation was required for prior fiscal years, are deemed to be correct. However, for the 2001-02 fiscal year and each fiscal year thereafter, property tax apportionment factors applied in allocating property tax revenues in a county described in the preceding sentence shall be determined on the basis of property tax apportionment factors for prior fiscal years that have been fully corrected and adjusted, pursuant to the review and recommendation of the Controller, as would be required in the absence of the preceding sentence."]
  -- CA:97.22@RTC97.22.199411673
  | .byCA_97_22 =>
    ["For the purposes of paragraph (1) of subdivision (c) of Section 97.2, “multicounty district” includes District 2 of the Alameda Contra Costa Transit District. This section shall be deemed to have become operative July 1, 1992, and the auditor is hereby authorized to adjust the 1993–94 distributions to the Educational Revenue Augmentation Fund accordingly."]
  -- CA:97.32@RTC97.32.199411673
  | .byCA_97_32 =>
    ["Notwithstanding Section 97.3, a special district does not include, for purposes of the reductions required by that section, a memorial district formed pursuant to Article 1 (commencing with Section 1170) of Chapter 1 of Part 2 of Division 6 of the Military and Veteran’s Code."]
  -- CA:97.35@RTC97.35.199411673
  | .byCA_97_35 =>
    ["Notwithstanding Section 97.3, the amount of property tax revenues of a community service district that is subject to reduction pursuant to that section shall not include those property tax revenues, up to the amount of ninety thousand dollars ($90,000), that are allocated by that district to “police protection and personal safety” activities, as indicated in the 1989–90 edition of the State Controller’s Report on the Financial Transactions of Special Districts in California."]
  -- CA:97.401@RTC97.401.201158
  | .byCA_97_401 =>
    ["Commencing February 1, 2012, the county auditor shall make the calculations required by Section 97.4 based on the amount deposited on behalf of each former redevelopment agency into the Redevelopment Property Tax Trust Fund pursuant to paragraph (1) of subdivision (c) of Section 34182 of the Health and Safety Code. The calculations required by Section 97.4 shall result in cities, counties, and special districts annually remitting to the Educational Revenue Augmentation Fund the same amounts they would have remitted but for the operation of Part 1.8 (commencing with Section 34161) and Part 1.85 (commencing with Section 34170) of Division 24 of the Health and Safety Code."]
  -- CA:97.75@RTC97.75.200421126
  | .byCA_97_75 =>
    ["Notwithstanding any other provision of law, for the 2004–05 and 2005–06 fiscal years, a county shall not impose a fee, charge, or other levy on a city, nor reduce a city’s allocation of ad valorem property tax revenue, in reimbursement for the services performed by the county under Sections 97.68 and 97.70. For the 2006–07 fiscal year and each fiscal year thereafter, a county may impose a fee, charge, or other levy on a city for these services, but the fee, charge, or other levy shall not exceed the actual cost of providing these services."]
  -- CA:97.77@RTC97.77.200421128
  | .byCA_97_77 =>
    ["An enterprise special district and a nonenterprise special district shall not pledge, on or after July 1, 2004, and before June 30, 2006, through a bond covenant to pay debt service costs on debt instruments issued by the district, any ad valorem property tax revenue that would otherwise be dedicated to the reduction required by Sections 97.72 and 97.73."]
  -- CA:98.03@RTC98.03.199411673
  | .byCA_98_03 =>
    ["For purposes of Section 98, the definition of qualifying city contained in subdivision (d) of that section shall not include the City of Foster City."]
  -- US:9834
  | .byUS_9834 =>
    ["For the imposition of tax on any failure of a group health plan to meet the requirements of this chapter, see section 4980D."]
  -- CA:12001@RTC12001.1941113
  | .byCA_12001 =>
    ["Unless the context otherwise requires, the definitions set forth in this article govern the construction of this part."]
  -- CA:12071@RTC12071.1961740
  | .byCA_12071 =>
    ["The definitions contained in this article apply with respect to ocean marine insurance."]
  -- CA:12072@RTC12072.1941113
  | .byCA_12072 =>
    ["“Current calendar year” means the calendar year for which underwriting profit is computed pursuant to Section 12073."]
  -- CA:12075@RTC12075.1941113
  | .byCA_12075 =>
    ["“Losses incurred” means gross losses incurred during the current calendar year under ocean marine contracts written within the United States, less reinsurance claims collected or collectible and salvages or recoveries collectible from any source applicable to the losses."]
  -- CA:12076@RTC12076.1941113
  | .byCA_12076 =>
    ["“Expenses incurred” includes specific and general expenses incurred in the current calendar year on ocean marine contracts written within the United States."]
  -- CA:12077@RTC12077.1941113
  | .byCA_12077 =>
    ["“Specific expenses” means expenses incurred directly and specifically in connection with earned ocean marine premiums, including all commissions, agency expenses, taxes, licenses, fees, and loss-adjustment expenses, less recoveries or reimbursements on account of or in connection with the commissions or other expenses collected or collectible because of reinsurance or from any other source."]
  -- CA:12078@RTC12078.1941113
  | .byCA_12078 =>
    ["“General expenses” means the portion of expenses not chargeable specifically to a particular class of insurance which is allocated to earned ocean marine premiums, consisting of that proportion of general or overhead expenses, including salaries of officers and employees, printing and stationery, and taxes of this State and of the United States, which the net premiums of ocean marine insurance written by the insurer bear to the total net premiums from all classes of insurance written by it during the current calendar year."]
  -- CA:12101@RTC12101.1941113
  | .byCA_12101 =>
    ["Every insurer transacting the business of ocean marine insurance in this State shall annually pay to the State a tax measured by that portion of the underwriting profit of the insurer from ocean marine insurance written in the United States, which the gross premiums of the insurer from ocean marine insurance written in this State bear to the gross premiums of the insurer from ocean marine insurance written within the United States, at the rate of 5 per cent."]
  -- CA:12102@RTC12102.1974311
  | .byCA_12102 =>
    ["The tax is in lieu of all other state, county and municipal taxes and licenses upon the marine insurer, except taxes upon real estate, any retaliatory exactions imposed by paragraph (3) of subdivision (f) of Section 28 of Article XIII of the Constitution, motor vehicle and other vehicle registration license fees and any other tax or license fee imposed by the state upon vehicles, motor vehicles or the operation thereof, and taxes assessed or levied against the insurer on account of any other class of insurance written by it."]
  -- CA:12105@RTC12105.1961740
  | .byCA_12105 =>
    ["If the insurer has not transacted ocean marine insurance in this State in each of the three calendar years immediately preceding the year in which a tax return is required to be filed, its tax shall be computed on the basis of its premiums and underwriting profits in the last completed calendar year. As soon as the insurer comes within the terms of Section 12104, the taxes computed under the provisions of this section for the two preceding calendar years shall be adjusted to equal the amount of the first tax computed under Section 12104. The adjustment shall be shown as an addition to, or a credit against, the tax computed upon business done in the third calendar year or as soon thereafter as possible."]
  -- CA:12106@RTC12106.1961740
  | .byCA_12106 =>
    ["In computing the tax of a marine insurer issuing participating policies, there shall not be included in underwriting profit the amounts refunded by the insurer on account of premiums previously paid by its policyholders."]
  -- CA:12221@RTC12221.202247427
  | .byCA_12221 =>
    ["In the case of an insurer not transacting title insurance in this State, the basis of the tax is, in respect to each year, the amount of gross premiums, less return premiums, received in such year by such insurer upon its business done in this State. “Gross premiums” do not include premiums received for reinsurance and for ocean marine insurance. Gross premiums of reciprocal or interinsurance exchanges shall be determined as provided in Section 1530 of the Insurance Code. For purposes of the tax imposed by this chapter, “gross premiums” shall be deemed to include home protection contract fees defined in Section 12740 of the Insurance Code. Notwithstanding the rate specified in Section 12202, for annuity policies or contracts that constitute qualified funding assets pursuant to Section 130(d) of Title 26 of the United States Code, the gross premiums tax rate for premiums received for those annuity policies and contracts shall be 0 percent for premiums received on or after January 1, 2023."]
  -- CA:12222@RTC12222.1974311
  | .byCA_12222 =>
    ["Funds accepted by a life insurer under an agreement which provides for an accumulation of funds to purchase annuities at future dates may be considered as “gross premiums received” either upon receipt or upon the actual application of such funds to the purchase of annuities. However, any interest credited to funds accumulated while under the latter alternative shall also be included in “gross premiums received,” and any funds taxed upon receipt, including any interest later credited thereto, shall not be subject to taxation upon the purchase of annuities. Each life insurer shall signify on its premium tax return covering premiums for the calendar year 1957 its election between such two alternatives. Thereafter an insurer shall not change such election without the consent of the commissioner. Any such funds taxed as “gross premiums” shall, in the event of withdrawal of the funds before their actual application to the purchase of annuities, be eligible to be included as “return premiums” if eligible therefor under the provisions of Section 28 of Article XIII of the Constitution."]
  -- CA:12232@RTC12232.1961740
  | .byCA_12232 =>
    ["“Investments,” as used in Section 12231, includes property acquired by an insurer in the settlement or adjustment of claims against it but excludes investments in title plants and title records. Income derived directly or indirectly from the use of title plants and title records is included in the basis of the tax."]
  -- CA:12240@RTC12240.20133310
  | .byCA_12240 =>
    ["In the case of a Medi-Cal managed care plan, the basis of the tax is, in respect to each year, total operating revenue."]
  -- CA:12241@RTC12241.20133310
  | .byCA_12241 =>
    ["For purposes of this article, “total operating revenue” means all amounts received by a Medi-Cal managed care plan in premium or capitation payments for the coverage or provision of all health care services, including, but not limited to, Medi-Cal services. Total operating revenue shall not include amounts received by a Medi-Cal managed care plan pursuant to a subcontract with a Medi-Cal managed care plan to provide health care services to Medi-Cal beneficiaries."]
  -- CA:12259@RTC12259.1969736
  | .byCA_12259 =>
    ["The provisions of this article apply to the State Compensation Insurance Fund as well as to private insurers."]
  -- CA:12411@RTC12411.1961740
  | .byCA_12411 =>
    ["A duplicate copy of each tax return received by the commissioner shall be promptly forwarded to the board."]
  -- CA:12424@RTC12424.1961740
  | .byCA_12424 =>
    ["The board shall make a deficiency assessment on the basis of a proposal submitted to it by the commissioner pursuant to Section 12422 or 12423."]
  -- CA:12435@RTC12435.1961740
  | .byCA_12435 =>
    ["A copy of each notice of a deficiency assessment made by the board shall be transmitted to the commissioner and the Controller. The Controller shall keep an appropriate record of all such assessments and any payments thereon."]
  -- CA:12682@RTC12682.1961740
  | .byCA_12682 =>
    ["Payment of the amount of the judgment recovered in the action shall be made to the Controller."]
  -- CA:12802@RTC12802.1961740
  | .byCA_12802 =>
    ["The commissioner shall give at least 10 days’ notice in writing to each insurer of the time and place of a hearing to show cause why its certificate of authority shall not be revoked. Upon hearing, the commissioner shall revoke the certificate of authority of each insurer which does not establish to his satisfaction at or before the hearing that the tax, interest, and penalties due from it have been paid."]
  -- CA:12803@RTC12803.1965510
  | .byCA_12803 =>
    ["An insurer whose certificate of authority has been revoked pursuant to this article may have the certificate restored by the commissioner during the period for which it was issued upon the payment by the insurer of all taxes, interest, and penalties due from it and the payment to the commissioner of a fee of five hundred dollars ($500)."]
  -- CA:12978@RTC12978.1982454153
  | .byCA_12978 =>
    ["No credit or refund shall be allowed or approved after four years after April 1st of the year following the year for which the overpayment was made, or with respect to a deficiency assessment made under Article 3 (commencing with Section 12421) of Chapter 4 after six months from the date the deficiency assessment becomes final, or after six months from the date of the overpayment, whichever period expires the later, unless a claim therefor is filed with the commissioner or the board within that period."]
  -- CA:13103@RTC13103.1961740
  | .byCA_13103 =>
    ["Within 90 days after the mailing of the notice of the board’s action upon a claim for refund or credit, the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in any county or city and county in the State in which the Attorney General has an office for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed. The Attorney General shall defend the action."]
  -- CA:13104@RTC13104.1961740
  | .byCA_13104 =>
    ["If the board fails to mail notice of its action on a claim for refund or credit within six months after the claim is filed with the board, the claimant may, prior to mailing of notice by the board of its action on the claim, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment."]
  -- CA:13151@RTC13151.1966144
  | .byCA_13151 =>
    ["All taxes, interest, and penalties collected under this part shall be transmitted to the State Treasurer to be deposited in the State Treasury to the credit of the Insurance Tax Fund, which is hereby created. Upon transmitting moneys to the State Treasurer, the commissioner shall furnish the Controller with a record of the amounts transmitted and the insurers from whom the moneys have been received."]
end TaxLaw.SingleDecisionsSpecificIncomeFromCA_23736_3Law
