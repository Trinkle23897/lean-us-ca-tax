import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureHistoricalCountyAidLaw
open Lean

inductive Code where
  | ca195x92
  | ca195x94
  | ca195x95
  | ca195x97
  | ca195x98
  | ca195x100
  | ca195x101
  | ca195x103
  | ca195x104
  | ca195x106
  | ca195x107
  | ca195x109
  | ca195x110
  | ca195x112
  | ca195x116
  | ca195x118
  | ca195x120
  | ca195x122
  | ca195x123
  | ca195x125
  | ca195x128
  | ca195x130
  | ca195x131
  | ca195x133
  | ca195x134
  | ca195x136
  | ca195x137
  | ca195x139
  | ca195x140
  | ca195x142
  | ca195x143
  | ca195x145
  | ca195x164
  | ca195x166
  | ca195x167
  | ca195x169
  | ca195x170
  | ca195x172
  | ca195x176
  | ca195x178
  | ca196x4
  | ca196x6
  | ca194
  | ca194x1
  | ca197
  | ca197x1
  | ca11408x5
  | ca30285
  | ca32258
  | ca38454x5
  | ca40105
  | ca41099
  | ca43159x1
  | ca43159x2
  | ca45158
  | ca46159
  | ca50112x6
  | ca55045x1
  | ca60210x5
  | ca6456
  | ca7657x5
  | ca8880
  | ca11453
  | ca30316
  | ca32387x5
  | ca38503x5
  | ca40156
  | ca41123x6
  | ca43444x3
  | ca45605x5
  | ca46407
  | ca50136x5
  | ca55205x5
  | ca60408
  | ca6704
  | ca8958
  | ca46452
  | ca60472
  | ca6812
  | ca9022
  | ca13108
  | ca43478
  | ca45708
  | ca46528
  | ca50149
  | ca55248
  | ca7076v2003871
  | ca7076x1
  | ca7076x2
  | ca7076x3
  | ca7076x4
  | ca40177
  | ca40177x1
  | ca40177x2
  | ca19722
  | ca30483
  | ca60709
  | ca7157
  | ca8407
  | ca19717
  | ca7156
  | ca50162
  | ca60608
  | ca8255
  | ca9255x1
  | ca30455
  | ca43651
  | ca46751
  | ca55381
  | ca9255
  | ca32455
  | ca50159
  | ca19195
  | ca7063
  | ca19571
  | ca19572
  | ca7057
  | ca7057x5
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca195x92 => "195.92"
  | .ca195x94 => "195.94"
  | .ca195x95 => "195.95"
  | .ca195x97 => "195.97"
  | .ca195x98 => "195.98"
  | .ca195x100 => "195.100"
  | .ca195x101 => "195.101"
  | .ca195x103 => "195.103"
  | .ca195x104 => "195.104"
  | .ca195x106 => "195.106"
  | .ca195x107 => "195.107"
  | .ca195x109 => "195.109"
  | .ca195x110 => "195.110"
  | .ca195x112 => "195.112"
  | .ca195x116 => "195.116"
  | .ca195x118 => "195.118"
  | .ca195x120 => "195.120"
  | .ca195x122 => "195.122"
  | .ca195x123 => "195.123"
  | .ca195x125 => "195.125"
  | .ca195x128 => "195.128"
  | .ca195x130 => "195.130"
  | .ca195x131 => "195.131"
  | .ca195x133 => "195.133"
  | .ca195x134 => "195.134"
  | .ca195x136 => "195.136"
  | .ca195x137 => "195.137"
  | .ca195x139 => "195.139"
  | .ca195x140 => "195.140"
  | .ca195x142 => "195.142"
  | .ca195x143 => "195.143"
  | .ca195x145 => "195.145"
  | .ca195x164 => "195.164"
  | .ca195x166 => "195.166"
  | .ca195x167 => "195.167"
  | .ca195x169 => "195.169"
  | .ca195x170 => "195.170"
  | .ca195x172 => "195.172"
  | .ca195x176 => "195.176"
  | .ca195x178 => "195.178"
  | .ca196x4 => "196.4"
  | .ca196x6 => "196.6"
  | .ca194 => "194"
  | .ca194x1 => "194.1"
  | .ca197 => "197"
  | .ca197x1 => "197.1"
  | .ca11408x5 => "11408.5"
  | .ca30285 => "30285"
  | .ca32258 => "32258"
  | .ca38454x5 => "38454.5"
  | .ca40105 => "40105"
  | .ca41099 => "41099"
  | .ca43159x1 => "43159.1"
  | .ca43159x2 => "43159.2"
  | .ca45158 => "45158"
  | .ca46159 => "46159"
  | .ca50112x6 => "50112.6"
  | .ca55045x1 => "55045.1"
  | .ca60210x5 => "60210.5"
  | .ca6456 => "6456"
  | .ca7657x5 => "7657.5"
  | .ca8880 => "8880"
  | .ca11453 => "11453"
  | .ca30316 => "30316"
  | .ca32387x5 => "32387.5"
  | .ca38503x5 => "38503.5"
  | .ca40156 => "40156"
  | .ca41123x6 => "41123.6"
  | .ca43444x3 => "43444.3"
  | .ca45605x5 => "45605.5"
  | .ca46407 => "46407"
  | .ca50136x5 => "50136.5"
  | .ca55205x5 => "55205.5"
  | .ca60408 => "60408"
  | .ca6704 => "6704"
  | .ca8958 => "8958"
  | .ca46452 => "46452"
  | .ca60472 => "60472"
  | .ca6812 => "6812"
  | .ca9022 => "9022"
  | .ca13108 => "13108"
  | .ca43478 => "43478"
  | .ca45708 => "45708"
  | .ca46528 => "46528"
  | .ca50149 => "50149"
  | .ca55248 => "55248"
  | .ca7076v2003871 => "CA:7076@RTC7076.2003871"
  | .ca7076x1 => "7076.1"
  | .ca7076x2 => "7076.2"
  | .ca7076x3 => "7076.3"
  | .ca7076x4 => "7076.4"
  | .ca40177 => "40177"
  | .ca40177x1 => "40177.1"
  | .ca40177x2 => "40177.2"
  | .ca19722 => "19722"
  | .ca30483 => "30483"
  | .ca60709 => "60709"
  | .ca7157 => "7157"
  | .ca8407 => "8407"
  | .ca19717 => "19717"
  | .ca7156 => "7156"
  | .ca50162 => "50162"
  | .ca60608 => "60608"
  | .ca8255 => "8255"
  | .ca9255x1 => "9255.1"
  | .ca30455 => "30455"
  | .ca43651 => "43651"
  | .ca46751 => "46751"
  | .ca55381 => "55381"
  | .ca9255 => "9255"
  | .ca32455 => "32455"
  | .ca50159 => "50159"
  | .ca19195 => "19195"
  | .ca7063 => "7063"
  | .ca19571 => "19571"
  | .ca19572 => "19572"
  | .ca7057 => "7057"
  | .ca7057x5 => "7057.5"

def Code.words : Code → List String
  -- CA:195.92@RTC195.92.20056232
  | .ca195x92 =>
    ["(a) By September 30, 2005, the auditors of the Counties of Kern, Los Angeles, Santa Barbara, and Ventura, which were the subject of the Governor’s proclamations of a state of emergency for the severe rainstorms that occurred in December 2004, January 2005, February 2005, or March 2005, that caused flash floods, mudslides, the accumulation of debris, and that washed out and damaged roads in those counties, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2004–05 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.94@RTC195.94.20056234
  | .ca195x94 =>
    ["(a) On or before June 30, 2006, each eligible county, as described in Section 195.92, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.93, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.92 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.93, the Controller shall allocate the amount of that excess to that eligible county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.95@RTC195.95.20056241
  | .ca195x95 =>
    ["(a) By September 30, 2005, the Auditor of Shasta County, which was the subject of the Governor’s Proclamation of a state of emergency for the wildfires that occurred in Shasta County during August 2004, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2004–05 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.97@RTC195.97.20056243
  | .ca195x97 =>
    ["(a) On or before June 30, 2006, Shasta County shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.96, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.95 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by Shasta County in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.96, the Controller shall allocate the amount of that excess to that county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.98@RTC195.98.20056222
  | .ca195x98 =>
    ["(a) By September 30, 2005, the auditors of the Counties of Orange, Riverside, San Bernardino, and San Diego, which counties were the subject of the Governor’s proclamations of a state of emergency for the severe rainstorms that occurred in December 2004, January 2005, February 2005, or March 2005, that caused flash floods, mudslides, the accumulation of debris, and that washed out and damaged roads in those counties, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2004-05 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.100@RTC195.100.20056224
  | .ca195x100 =>
    ["(a) On or before June 30, 2006, each eligible county, as described in Section 195.98, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.99, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.98 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.99, the Controller shall allocate the amount of that excess to that eligible county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.101@RTC195.101.20068962
  | .ca195x101 =>
    ["(a) In fiscal year 2005–06, the auditors of the Counties of Del Norte, Humboldt, Lake, Mendocino, Napa, Sonoma, and Trinity, which counties were the subject of the Governor’s proclamations of a state of emergency for the severe rainstorms that occurred from December 19, 2005, to January 3, 2006, and caused flash floods, mudslides, the accumulation of debris, and that washed-out and damaged roads in those counties, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2005–06 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.103@RTC195.103.20068964
  | .ca195x103 =>
    ["(a) On or before June 30, 2007, each eligible county, as described in Section 195.101, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.102, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.101 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.102, the Controller shall allocate the amount of that excess to that eligible county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.104@RTC195.104.20068972
  | .ca195x104 =>
    ["(a) By September 30, 2006, the auditors of the Counties of Alameda, Alpine, Amador, Butte, Calaveras, Colusa, Contra Costa, El Dorado, Fresno, Kings, Lake, Lassen, Madera, Marin, Mariposa, Merced, Monterey, Napa, Nevada, Placer, Plumas, Sacramento, San Joaquin, San Luis Obispo, San Mateo, Santa Cruz, Shasta, Sierra, Siskiyou, Solano, Sonoma, Stanislaus, Sutter, Tulare, Tuolumne, Yolo, and Yuba, which were the subject of the Governor’s proclamations of a state of emergency for the severe rainstorms that occurred during the period from December 19, 2005, to April 16, 2006, inclusive, that caused flooding, mudslides, the accumulation of debris, and that washed-out and damaged roads in those counties, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2005–06 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) By September 30, 2006, the auditor of the County of San Bernardino, which was the subject of the Governor’s proclamation of a state of emergency for the wildfires that commenced on July 9, 2006, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2005–06 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(c) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.106@RTC195.106.20068974
  | .ca195x106 =>
    ["(a) On or before June 30, 2007, each eligible county, as described in Section 195.104, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.105, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.104 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.105, the Controller shall allocate the amount of that excess to that eligible county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.107@RTC195.107.20072241
  | .ca195x107 =>
    ["(a) By October 31, 2007, the auditor of the County of Ventura, which was the subject of the Governor’s proclamations of a state of emergency during the 2006 calendar year, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2006–07 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of those disasters, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.109@RTC195.109.20072243
  | .ca195x109 =>
    ["(a) On or before June 30, 2008, the eligible county, as described in Section 195.107, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.108, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.107 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.108, the Controller shall allocate the amount of that excess to that eligible county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.110@RTC195.110.20072221
  | .ca195x110 =>
    ["(a) By October 31, 2007, the auditor of the County of Riverside, which was the subject of the Governor’s proclamation of a state of emergency for the wildfires that commenced on October 26, 2006, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2006–07 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.112@RTC195.112.20072223
  | .ca195x112 =>
    ["(a) On or before June 30, 2008, each eligible county, as described in Section 195.110, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.111, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.110 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.111, the Controller shall allocate the amount of that excess to that eligible county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.116@RTC195.116.20072231
  | .ca195x116 =>
    ["(a) By October 31, 2007, the auditors of the Counties of El Dorado, Fresno, Imperial, Kern, Kings, Madera, Merced, Monterey, Riverside, San Bernardino, San Diego, San Luis Obispo, Santa Barbara, Santa Clara, Stanislaus, Tulare, Ventura, and Yuba that were the subject of the Governor’s proclamations of a state of emergency for the severe freezing conditions that commenced January 11, 2007, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2006–07 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.118@RTC195.118.20072233
  | .ca195x118 =>
    ["(a) On or before June 30, 2008, each eligible county, as described in Section 195.116, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.117, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.116 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.117, the Controller shall allocate the amount of that excess to that eligible county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.120@RTC195.120.20083861
  | .ca195x120 =>
    ["(a) By October 31, 2008, the auditor of the County of El Dorado, which was the subject of the Governor’s proclamation of a state of emergency for the wildfires that commenced on June 24, 2007, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2007–08 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.122@RTC195.122.20083862
  | .ca195x122 =>
    ["(a) On or before June 30, 2009, the eligible county, as described in Section 195.120, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.121, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.120 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by the eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.121, the Controller shall allocate the amount of that excess to that eligible county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.123@RTC195.123.20072247
  | .ca195x123 =>
    ["(a) By September 30, 2008, the auditors of the Counties of Santa Barbara and Ventura, which were the subject of the Governor’s proclamation of a state of emergency for the Zaca Fire that commenced on July 4, 2007, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2007–08 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.125@RTC195.125.20072249
  | .ca195x125 =>
    ["(a) On or before June 30, 2009, the eligible county, as described in Section 195.123, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.124, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.123 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by the eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.124, the Controller shall allocate the amount of that excess to that eligible county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.128@RTC195.128.20083863
  | .ca195x128 =>
    ["(a) By October 30, 2008, the auditors of the Counties of Los Angeles, Orange, Riverside, San Bernardino, San Diego, Santa Barbara, and Ventura, which were the subject of the Governor’s disaster proclamations of September 15, 2007, and October 21, 2007, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2008–09 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of those disasters, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.130@RTC195.130.20083865
  | .ca195x130 =>
    ["(a) On or before June 30, 2009, the eligible county, as described in Section 195.128, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.129, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.128 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.129, the Controller shall allocate the amount of that excess to that eligible county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.131@RTC195.131.20083866
  | .ca195x131 =>
    ["(a) By October 30, 2008, the auditor of the County of Riverside, which was the subject of the Governor’s proclamation of a state of emergency for the extremely strong and damaging winds that commenced on October 20, 2007, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2008–09 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of those disasters, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.133@RTC195.133.20083868
  | .ca195x133 =>
    ["(a) On or before June 30, 2009, the eligible county, as described in Section 195.131, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.132, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.131 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.132, the Controller shall allocate the amount of that excess to that eligible county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.134@RTC195.134.20083869
  | .ca195x134 =>
    ["(a) By September 30, 2009, the auditors of the Counties of Butte, Kern, Mariposa, Mendocino, Monterey, Plumas, Santa Clara, Santa Cruz, Shasta, and Trinity, which were the subject of the Governor’s proclamations of a state of emergency for the wildfires that occurred during May or June 2008, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2008–09 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of those disasters, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.136@RTC195.136.200838611
  | .ca195x136 =>
    ["(a) On or before June 30, 2010, the eligible county, as described in Section 195.134, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.135, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.134 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.135, the Controller shall allocate the amount of that excess to that eligible county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.137@RTC195.137.200838612
  | .ca195x137 =>
    ["(a) By September 30, 2009, the auditor of the County of Santa Barbara, which was the subject of the Governor’s proclamation of a state of emergency for wildfires that commenced on July 1, 2008, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2008–09 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of those disasters, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.139@RTC195.139.200838614
  | .ca195x139 =>
    ["(a) On or before June 30, 2010, an eligible county, as described in Section 195.137, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.138, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.137 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.138, the Controller shall allocate the amount of that excess to that eligible county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.140@RTC195.140.200838615
  | .ca195x140 =>
    ["(a) By September 30, 2009, the auditor of the County of Inyo, which was the subject of the Governor’s proclamations of a state of emergency for wildfires that commenced on July 6, 2007, and the severe rainstorms that commenced on July 12, 2008, and caused flash floods, landslides, the accumulation of debris, and that washed-out and damaged roads in that county, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2008–09 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.142@RTC195.142.200838617
  | .ca195x142 =>
    ["(a) On or before June 30, 2010, each eligible county, as described in Section 195.140, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.141, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.140 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.141, the Controller shall allocate the amount of that excess to that eligible county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.143@RTC195.143.200838618
  | .ca195x143 =>
    ["(a) By September 30, 2009, the auditor of the County of Humboldt, which was the subject of the Governor’s proclamation of a state of emergency for wildfires that commenced on May 22, 2008, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2008–09 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of those disasters, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.145@RTC195.145.200838620
  | .ca195x145 =>
    ["(a) On or before June 30, 2010, an eligible county, as described in Section 195.143, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.144, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.143 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.144, the Controller shall allocate the amount of that excess to that eligible county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.164@RTC195.164.20104491
  | .ca195x164 =>
    ["(a) By October 30, 2010, the auditor of the County of Humboldt, which was the subject of the Governor’s proclamation of a state of emergency for the earthquake that occurred on January 9, 2010, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2009–10 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.166@RTC195.166.20104493
  | .ca195x166 =>
    ["(a) On or before June 30, 2011, an eligible county, as described in Section 195.164, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.165, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.164 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.165, the Controller shall allocate the amount of that excess to that eligible county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.167@RTC195.167.20104471
  | .ca195x167 =>
    ["(a) By October 30, 2010, the auditors of the Counties of Calaveras, Imperial, Los Angeles, Orange, Riverside, San Bernardino, San Francisco, and Siskiyou, which were the subject of the Governor’s proclamations of a state of emergency for the severe winter storms that commenced in January 2010 that caused damage by the severe rainstorms, heavy snows, floods, or mudslides, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2009–10 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of those disasters, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.169@RTC195.169.20104473
  | .ca195x169 =>
    ["(a) On or before June 30, 2011, an eligible county, as described in Section 195.167, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.168, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.167 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.168, the Controller shall allocate the amount of that excess to that eligible county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.170@RTC195.170.20104612
  | .ca195x170 =>
    ["(a) By October 30, 2010, the auditor of the County of Imperial, which was the subject of the Governor’s proclamation of a state of emergency for the earthquake that occurred on April 4, 2010, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2009–10 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.172@RTC195.172.20104614
  | .ca195x172 =>
    ["(a) On or before June 30, 2011, an eligible county, as described in Section 195.170, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.171, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.170 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.171, the Controller shall allocate the amount of that excess to that eligible county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.176@RTC195.176.201021
  | .ca195x176 =>
    ["(a) By October 30, 2011, the auditor of the County of San Mateo, which was the subject of the Governor’s proclamation of a state of emergency for the explosion and fire that occurred on September 9, 2010, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2010–11 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of the explosion and fire, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.178@RTC195.178.201023
  | .ca195x178 =>
    ["(a) On or before June 30, 2012, the County of San Mateo shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.177, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.176 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by the County of San Mateo in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.177, the Controller shall allocate the amount of that excess to that county.",
    "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.4@RTC196.4.201347114
  | .ca196x4 =>
    ["(a) In the 1991–92 fiscal year, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of the Oakland/Berkeley Fire that occurred in October 1991, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for that fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts), county offices of education, and community college districts.",
    "(b) In the 1991–92 fiscal year, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of the Painted Cave Fire that occurred in June 1990, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 1990–91 fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic aid school districts), county offices of education, and community college districts.",
    "(c) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, as it read on January 1, 2013, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.6@RTC196.6.1992205
  | .ca196x6 =>
    ["(a) On or before December 31, 1992, each eligible county, as described in subdivision (a) of Section 196.4, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.4, less the actual amount of its property tax revenue lost in the immediately preceding fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts), county offices of education, and community college districts. If the amount computed pursuant to this subdivision for an eligible county described in this subdivision is less than zero, the Controller shall allocate that amount to the county.",
    "(b) On or before December 31, 1992, each eligible county, as described in subdivision (b) of Section 196.4, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.4, less the actual amount of its property tax revenue lost in the 1990–91 fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts), county offices of education, and community college districts. If the amount computed pursuant to this subdivision for an eligible county as described in this subdivision is less than zero, the Controller shall allocate that amount to the county.",
    "(c) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:194@RTC194.20034719
  | .ca194 =>
    ["As used in this chapter:",
    "(a) “Eligible county” means a county that meets both of the following requirements:",
    "(1) Has been proclaimed by the Governor to be in a state of emergency.",
    "(2) Has adopted an ordinance providing property tax relief for disaster victims as provided in Section 170.",
    "(b) “Eligible property” means real property and any manufactured home, including any new construction that was completed or any change in ownership that occurred prior to the date of the disaster that meets both of the following requirements:",
    "(1) Is located in an eligible county.",
    "(2) Has sustained substantial disaster damage and the disaster resulted in the issuance of a state of emergency proclamation by the Governor.",
    "“Eligible property” does not include any real property or any manufactured home, whether or not it otherwise qualifies as eligible property, if that real property or manufactured home was purchased or otherwise acquired by a claimant for relief under this chapter after the last date on which the disaster occurred.",
    "(c) “Fair market value” means “full cash value” or “fair market value” as defined in Section 110.",
    "(d) “Next property tax installment payment date” means December 10 or April 10, whichever date occurs first after the last date on which the eligible property was damaged.",
    "(e) “Property tax deferral claim” means a claim filed by the owner of eligible property in conjunction with, or in addition to, the filing of an application for reassessment of that property pursuant to Section 170, that enables the owner to defer payment of the next installment of taxes on property on the regular secured roll for the current fiscal year, as provided in Section 194.1 or to defer payment of taxes on property on the supplemental roll for the current fiscal year, as provided in Section 194.9.",
    "(f) “Substantial disaster damage,” as to real property located in a county declared to be a disaster by the Governor, means, with respect to real property and any manufactured home that has received the homeowners’ exemption or is eligible for the exemption as of the most recent lien date, damage amounting to at least 10 percent of its fair market value or ten thousand dollars ($10,000), whichever is less; and, with respect to other property, damage to the parcel of at least 20 percent of its fair market value immediately preceding the disaster causing the damage."]
  -- CA:194.1@RTC194.1.20181491
  | .ca194x1 =>
    ["(a) Any owner of eligible property who files on or before the next property tax installment payment date, as defined in Section 194, a claim for reassessment pursuant to Section 170, or whose property is otherwise reassessed pursuant to Section 170, may, in conjunction with the claim for reassessment, apply to the county assessor to defer payment of that installment of property taxes on the regular secured roll for the current fiscal year with respect to that property which are due no later than that date which immediately follows the disaster which resulted in substantial disaster damage.",
    "(b) If, pursuant to Section 170, a timely claim for deferral is filed, the payment shall be deferred without penalty or interest until one of the following occur:",
    "(1) The assessor has reassessed the property and a corrected bill prepared pursuant to Section 170 has been sent to the property owner. Taxes on the corrected tax bill deferred pursuant to this paragraph are due and payable for the current year taxes on either December 10 for the first installment or April 10 for the second installment, or 30 days after the date that the bill is mailed or electronically transmitted to the owner, whichever is later. If the taxes on the corrected bill are unpaid thereafter, the taxes become delinquent as provided in Section 2610.5 and shall be subject to the penalty provided by law.",
    "(2) The assessor has determined that the property is not eligible to be reassessed pursuant to Section 170, and the assessor has so notified the property owner. Taxes deferred pursuant to this paragraph are due and payable for the current year taxes on either December 10 for the first installment or April 10 for the second installment, or within 30 days of the latter of the date of mailing printed on the assessor’s notice or the postmark date on the assessor’s notice, whichever is later. If deferred taxes are unpaid thereafter, the taxes become delinquent as provided in Section 2610.5 and shall be subject to the penalty provided by law.",
    "(c) If, following reassessment pursuant to subdivision (a), the assessor determines that an owner who applied and was granted a deferral of property taxes did not file the claim in good faith, the owner shall be assessed a delinquency penalty for the nonpayment of the deferred taxes.",
    "(d) This section does not apply to property taxes paid through impound accounts."]
  -- CA:197@RTC197.200277513
  | .ca197 =>
    ["As used in this chapter:",
    "(a) “Eligible county” means a county which meets both of the following requirements:",
    "(1) Has been proclaimed by the Governor to be in a state of disaster as a result of the earthquake and aftershocks which occurred in California during October 1989.",
    "(2) Has adopted an ordinance providing property tax relief for earthquake, aftershock, and fire disaster victims as provided in Section 170.",
    "(b) “Eligible property” means real property and any manufactured home, including any new construction which was completed or any change in ownership which occurred prior to October 17, 1989, which meets both of the following requirements:",
    "(1) Is located in an eligible county.",
    "(2) Has sustained substantial disaster damage due to the earthquake or aftershocks occurring during 1989, which earthquake and aftershocks resulted in the issuance of disaster proclamations by the Governor.",
    "“Eligible property” does not include any real property or any manufactured home, whether or not it otherwise qualifies as eligible property, if that real property or manufactured home was purchased or otherwise acquired by a claimant for relief under this chapter after October 17, 1989.",
    "(c) “Substantial disaster damage,” as to real property located in a county declared to be a disaster by the Governor as a result of the earthquake and aftershocks occurring in October 1989, means, with respect to real property and any manufactured home which has received the homeowners’ exemption or is eligible for the exemption as of March 1, 1989, damage amounting to at least 10 percent of its fair market value or five thousand dollars ($5,000), whichever is less; and, with respect to other property, damage to the parcel of at least 20 percent of its fair market value immediately preceding the disaster causing the damage.",
    "(d) “Fair market value” means “full cash value” or “fair market value” as defined in Section 110.",
    "(e) “Property tax deferral claim” means a claim filed by the owner of eligible property in conjunction with or in addition to the filing of an application for reassessment of that property pursuant to Section 170, which enables the owner to defer payment of the December 10, 1989, installment of taxes on property on the regular secured roll for the 1989–90 fiscal year, as provided in Section 197.1, or to defer payment of taxes on property on the supplemental roll for the 1989–90 fiscal year, as provided in Section 197.9."]
  -- CA:197.1@RTC197.1.1989166
  | .ca197x1 =>
    ["(a) Any owner of eligible property who files on or before December 10, 1989, a claim for reassessment pursuant to Section 170 may apply to the county assessor to defer payment of the first installment of property taxes on the regular secured roll for the 1989–90 fiscal year with respect to that property which are due no later than December 10, 1989. If a timely claim is filed, the payment shall be deferred without penalty or interest until the assessor has reassessed the property and a corrected bill prepared pursuant to the provisions of Section 170 has been sent to the property owner. Taxes deferred pursuant to this section are due 30 days after receipt by the owner of the corrected tax bill and if unpaid thereafter are delinquent as provided in Section 2610.5 and shall be subject to the penalty provided by law.",
    "(b) If, following reassessment pursuant to subdivision (a), the assessor determines that an owner who applied and was granted a deferral of property taxes did not file the claim in good faith, the owner shall be assessed a delinquency penalty for the nonpayment of the deferred taxes.",
    "(c) The provisions of this section do not apply to property taxes paid through impound accounts."]
  -- CA:11408.5@RTC11408.5.200734237
  | .ca11408x5 =>
    ["(a) Under regulations prescribed by the board, if:",
    "(1) A tax liability under this part was understated by a failure to pay a tax levied and required to be paid under this part, by the omission of an amount properly includable therein, or by erroneous deductions or credits claimed, and the understatement of tax liability is attributable to one spouse; or any amount of the tax was unpaid and the nonpayment of the tax liability is attributable to one spouse.",
    "(2) The other spouse establishes that he or she did not know of, and had no reason to know of, that understatement or nonpayment.",
    "(3) Taking into account whether or not the other spouse significantly benefited directly or indirectly from the understatement or the nonpayment and taking into account all other facts and circumstances, it is inequitable to hold the other spouse liable for the deficiency in tax attributable to that understatement or nonpayment,",
    "then the other spouse shall be relieved of liability for tax (including interest, penalties, and other amounts) to the extent that the liability is attributable to that understatement or nonpayment of tax.",
    "(b) For purposes of this section, the determination of the spouse to whom items of understatement or nonpayment are attributable shall be made without regard to community property laws.",
    "(c) This section shall apply to all calendar years subject to the provisions of this part, but shall not apply to any calendar year that is more than five years from the final date on the board-issued determination, five years from the return due date for nonpayment on a return, or one year from the first contact with the spouse making a claim under this section; or that has been closed by res judicata, whichever is later.",
    "(d) For purposes of paragraph (2) of subdivision (a), “reason to know” means whether or not a reasonably prudent person would have had reason to know of the understatement or nonpayment.",
    "(e) For purposes of this section, with respect to a failure to pay a levy or an omission of an item from the payment, “attributable to one spouse” may be determined by whether a spouse rendered substantial service as a person that owns a private railroad car operated upon the railroads in this state to which the understatement is attributable. If neither spouse rendered substantial services as such a person, then the attribution of applicable items of understatement shall be treated as community property.",
    "(f) Under procedures prescribed by the board, if, taking into account all the facts and circumstances, it is inequitable to hold the other spouse liable for any unpaid tax or any deficiency (or any portion of either) attributable to any item for which relief is not available under subdivision (a), the board may relieve the other spouse of that liability.",
    "(g) For purposes of this section, registered domestic partners, as defined in Section 297 of the Family Code, have the same rights, protections, and benefits as provided by this section, and are subject to the same responsibilities, obligations, and duties as imposed by this section, as are granted to and imposed upon spouses.",
    "(h) The relief provided by this section shall apply retroactively to liabilities arising prior to the effective date of this section."]
  -- CA:30285@RTC30285.200734242
  | .ca30285 =>
    ["(a) Under regulations prescribed by the board, if:",
    "(1) A tax liability under this part was understated by a failure to file a return or report, or both, required to be filed under this part, by the omission of an amount properly includable therein, or by erroneous deductions or credits claimed on a return or report, or both, and the understatement of tax liability is attributable to one spouse; or any amount of the tax reported on a return or report, or both, was unpaid and the nonpayment of the reported tax liability is attributable to one spouse.",
    "(2) The other spouse establishes that he or she did not know of, and had no reason to know of, that understatement or nonpayment.",
    "(3) Taking into account whether or not the other spouse significantly benefited directly or indirectly from the understatement or the nonpayment and taking into account all other facts and circumstances, it is inequitable to hold the other spouse liable for the deficiency in tax attributable to that understatement or nonpayment,",
    "then the other spouse shall be relieved of liability for tax (including interest, penalties, and other amounts) to the extent that the liability is attributable to that understatement or nonpayment of tax.",
    "(b) For purposes of this section, the determination of the spouse to whom items of understatement or nonpayment are attributable shall be made without regard to community property laws.",
    "(c) This section shall apply to all calendar months subject to the provisions of this part, but shall not apply to any calendar month that is more than five years from the final date on the board-issued determination, five years from the return or report due date for nonpayment on a return or report, or one year from the first contact with the spouse making a claim under this section; or that has been closed by res judicata, whichever is later.",
    "(d) For purposes of paragraph (2) of subdivision (a), “reason to know” means whether or not a reasonably prudent person would have had reason to know of the understatement or nonpayment.",
    "(e) For purposes of this section, with respect to a failure to file a return or report, or both, or an omission of an item from the return or report, or both, “attributable to one spouse” may be determined by whether a spouse rendered substantial service as a distributor of cigarettes or tobacco products or who sells or accepts orders for cigarettes or tobacco products to be transported to a consumer in this state from somewhere out of this state to which the understatement is attributable. If neither spouse rendered substantial services as a distributor, then the attribution of applicable items of understatement shall be treated as community property. An erroneous deduction or credit shall be attributable to the spouse who caused that deduction or credit to be entered on the return or report, or both.",
    "(f) Under procedures prescribed by the board, if, taking into account all the facts and circumstances, it is inequitable to hold the other spouse liable for any unpaid tax or any deficiency (or any portion of either) attributable to any item for which relief is not available under subdivision (a), the board may relieve the other spouse of that liability.",
    "(g) For purposes of this section, registered domestic partners, as defined in Section 297 of the Family Code, have the same rights, protections, and benefits as provided by this section, and are subject to the same responsibilities, obligations, and duties as imposed by this section, as are granted to and imposed upon spouses.",
    "(h) The relief provided by this section shall apply retroactively to liabilities arising prior to the effective date of this section."]
  -- CA:32258@RTC32258.2008179202
  | .ca32258 =>
    ["(a) Under regulations prescribed by the board, if:",
    "(1) A tax liability under this part was understated by a failure to file a return required to be filed under this part, by the omission of an amount properly includable therein, or by erroneous deductions or credits claimed on a return, and the understatement of tax liability is attributable to one spouse; or any amount of the tax reported on a return was unpaid and the nonpayment of the reported tax liability is attributable to one spouse.",
    "(2) The other spouse establishes that he or she did not know of, and had no reason to know of, that understatement or nonpayment.",
    "(3) Taking into account whether the other spouse significantly benefited directly or indirectly from the understatement or the nonpayment and taking into account all other facts and circumstances, it is inequitable to hold the other spouse liable for the deficiency in tax attributable to that understatement or nonpayment,",
    "then the other spouse shall be relieved of liability for tax, including interest, penalties, and other amounts, to the extent that the liability is attributable to that understatement or nonpayment of tax.",
    "(b) For purposes of this section, the determination of the spouse to whom items of understatement or nonpayment are attributable shall be made without regard to community property laws.",
    "(c) This section shall apply to all calendar months, quarters, or years subject to this part, but shall not apply to a calendar month, quarter, or year that is more than five years from the final date on the board-issued determination, five years from the return due date for nonpayment on a return, or one year from the first contact with the spouse making a claim under this section; or that has been closed by res judicata, whichever is later.",
    "(d) For purposes of paragraph (2) of subdivision (a), “reason to know” means whether a reasonably prudent person would have had reason to know of the understatement or nonpayment.",
    "(e) For purposes of this section, with respect to a failure to file a return or an omission of an item from the return, “attributable to one spouse” may be determined by whether a spouse rendered substantial service as a manufacturer, winegrower, importer, or seller of beer or wine, or as a manufacturer, distilled spirits manufacturer’s agent, brandy manufacturer, rectifier, wholesaler, or seller of distilled spirits to which the understatement is attributable. If neither spouse rendered substantial services as a manufacturer, winegrower, importer, or seller of beer or wine, or as a manufacturer, distilled spirits manufacturer’s agent, brandy manufacturer, rectifier, wholesaler, or seller of distilled spirits, then the attribution of applicable items of understatement shall be treated as community property. An erroneous deduction or credit shall be attributable to the spouse who caused that deduction or credit to be entered on the return.",
    "(f) Under procedures prescribed by the board, if, taking into account all the facts and circumstances, it is inequitable to hold the other spouse liable for an unpaid tax or any deficiency, or any portion of either, attributable to an item for which relief is not available under subdivision (a), the board may relieve the other spouse of that liability.",
    "(g) For purposes of this section, registered domestic partners, as defined in Section 297 of the Family Code, have the same rights, protections, and benefits as provided by this section, and are subject to the same responsibilities, obligations, and duties as imposed by this section, as are granted to and imposed upon spouses.",
    "(h) The relief provided by this section shall apply retroactively to liabilities arising prior to January 1, 2008."]
  -- CA:38454.5@RTC38454.5.200734244
  | .ca38454x5 =>
    ["(a) Under regulations prescribed by the board, if:",
    "(1) A tax liability under this part was understated by a failure to file a return required to be filed under this part, by the omission of an amount properly includable therein, or by erroneous deductions or credits claimed on a return, and the understatement of tax liability is attributable to one spouse; or any amount of the tax reported on a return was unpaid and the nonpayment of the reported tax liability is attributable to one spouse.",
    "(2) The other spouse establishes that he or she did not know of, and had no reason to know of, that understatement or nonpayment.",
    "(3) Taking into account whether or not the other spouse significantly benefited directly or indirectly from the understatement or the nonpayment and taking into account all other facts and circumstances, it is inequitable to hold the other spouse liable for the deficiency in tax attributable to that understatement or nonpayment,",
    "then the other spouse shall be relieved of liability for tax (including interest, penalties, and other amounts) to the extent that the liability is attributable to that understatement or nonpayment of tax.",
    "(b) For purposes of this section, the determination of the spouse to whom items of understatement or nonpayment are attributable shall be made without regard to community property laws.",
    "(c) This section shall apply to all calendar quarters subject to the provisions of this part, but shall not apply to any calendar quarter that is more than five years from the final date on the board-issued determination, five years from the return due date for nonpayment on a return, or one year from the first contact with the spouse making a claim under this section; or that has been closed by res judicata, whichever is later.",
    "(d) For purposes of paragraph (2) of subdivision (a), “reason to know” means whether or not a reasonably prudent person would have had reason to know of the understatement or nonpayment.",
    "(e) For purposes of this section, with respect to a failure to file a return or an omission of an item from the return, “attributable to one spouse” may be determined by whether a spouse rendered substantial service as a timber owner who harvests timber or causes it to be harvested, is first to acquire title to felled or downed timber from an exempt person or agency, or without authorization, harvests or causes to be harvested timber owned by another to which the understatement is attributable. If neither spouse rendered substantial services as a timber owner, then the attribution of applicable items of understatement shall be treated as community property. An erroneous deduction or credit shall be attributable to the spouse who caused that deduction or credit to be entered on the return.",
    "(f) Under procedures prescribed by the board, if, taking into account all the facts and circumstances, it is inequitable to hold the other spouse liable for any unpaid tax or any deficiency (or any portion of either) attributable to any item for which relief is not available under subdivision (a), the board may relieve the other spouse of that liability.",
    "(g) For purposes of this section, registered domestic partners, as defined in Section 297 of the Family Code, have the same rights, protections, and benefits as provided by this section, and are subject to the same responsibilities, obligations, and duties as imposed by this section, as are granted to and imposed upon spouses.",
    "(h) The relief provided by this section shall apply retroactively to liabilities arising prior to the effective date of this section."]
  -- CA:40105@RTC40105.200734245
  | .ca40105 =>
    ["(a) Under regulations prescribed by the board, if:",
    "(1) A surcharge liability under this part was understated by a failure to file a return required to be filed under this part, by the omission of an amount properly includable therein, or by erroneous deductions or credits claimed on a return, and the understatement of surcharge liability is attributable to one spouse; or any amount of the surcharge reported on a return was unpaid and the nonpayment of the reported surcharge liability is attributable to one spouse.",
    "(2) The other spouse establishes that he or she did not know of, and had no reason to know of, that understatement or nonpayment.",
    "(3) Taking into account whether or not the other spouse significantly benefited directly or indirectly from the understatement or the nonpayment and taking into account all other facts and circumstances, it is inequitable to hold the other spouse liable for the deficiency in surcharge attributable to that understatement or nonpayment,",
    "then the other spouse shall be relieved of liability for the surcharge (including interest, penalties, and other amounts) to the extent that the liability is attributable to that understatement or nonpayment of the surcharge.",
    "(b) For purposes of this section, the determination of the spouse to whom items of understatement or nonpayment are attributable shall be made without regard to community property laws.",
    "(c) This section shall apply to all calendar quarters subject to the provisions of this part, but shall not apply to any calendar quarter that is more than five years from the final date on the board-issued determination, five years from the return due date for nonpayment on a return, or one year from the first contact with the spouse making a claim under this section; or that has been closed by res judicata, whichever is later.",
    "(d) For purposes of paragraph (2) of subdivision (a), “reason to know” means whether or not a reasonably prudent person would have had reason to know of the understatement or nonpayment.",
    "(e) For purposes of this section, with respect to a failure to file a return or an omission of an item from the return, “attributable to one spouse” may be determined by whether a spouse rendered substantial service as an electric utility making sales of electrical energy or as a consumer of electrical energy to which the understatement is attributable. If neither spouse rendered substantial services as an electric utility or a consumer, then the attribution of applicable items of understatement shall be treated as community property. An erroneous deduction or credit shall be attributable to the spouse who caused that deduction or credit to be entered on the return.",
    "(f) Under procedures prescribed by the board, if, taking into account all the facts and circumstances, it is inequitable to hold the other spouse liable for any unpaid surcharge or any deficiency (or any portion of either) attributable to any item for which relief is not available under subdivision (a), the board may relieve the other spouse of that liability.",
    "(g) For purposes of this section, registered domestic partners, as defined in Section 297 of the Family Code, have the same rights, protections, and benefits as provided by this section, and are subject to the same responsibilities, obligations, and duties as imposed by this section, as are granted to and imposed upon spouses.",
    "(h) The relief provided by this section shall apply retroactively to liabilities arising prior to the effective date of this section."]
  -- CA:41099@RTC41099.202143299
  | .ca41099 =>
    ["(a) Under regulations prescribed by the department, if:",
    "(1) A surcharge liability under this part was understated by a failure to file a return required to be filed under this part, by the omission of an amount properly includable therein, or by erroneous deductions or credits claimed on a return, and the understatement of surcharge liability is attributable to one spouse; or any amount of the surcharge reported on a return was unpaid and the nonpayment of the reported surcharge liability is attributable to one spouse.",
    "(2) The other spouse establishes that the other spouse did not know of, and had no reason to know of, that understatement or nonpayment.",
    "(3) Taking into account whether the other spouse significantly benefited directly or indirectly from the understatement or the nonpayment and taking into account all other facts and circumstances, it is inequitable to hold the other spouse liable for the deficiency in surcharge attributable to that understatement or nonpayment, then the other spouse shall be relieved of liability for the surcharge, including interest, penalties, and other amounts, to the extent that the liability is attributable to that understatement or nonpayment of the surcharge.",
    "(b) For purposes of this section, the determination of the spouse to whom items of understatement or nonpayment are attributable shall be made without regard to community property laws.",
    "(c) This section shall apply to all calendar months, quarters, or years subject to the provisions of this part, but shall not apply to a calendar month, quarter, or year that is more than five years from the final date on the department-issued determination, five years from the return due date for nonpayment on a return, or one year from the first contact with the spouse making a claim under this section; or that has been closed by res judicata, whichever is later.",
    "(d) For purposes of paragraph (2) of subdivision (a), “reason to know” means whether a reasonably prudent person would have had reason to know of the understatement or nonpayment.",
    "(e) For purposes of this section, with respect to a failure to file a return or an omission of an item from the return, “attributable to one spouse” may be determined by whether a spouse rendered substantial service as a service supplier for each access line subscribed by service users or a sellers collection from each prepaid consumer’s purchase of prepaid mobile telephony services, or an access line or purchase of prepaid mobile telephony services to which the understatement is attributable. If neither spouse rendered substantial services as a service supplier, seller, or as a service user, then the attribution of applicable items of understatement shall be treated as community property. An erroneous deduction or credit shall be attributable to the spouse who caused that deduction or credit to be entered on the return.",
    "(f) Under procedures prescribed by the department, if, taking into account all the facts and circumstances, it is inequitable to hold the other spouse liable for an unpaid surcharge or deficiency, or any portion of either, attributable to any item for which relief is not available under subdivision (a), the department may relieve the other spouse of that liability.",
    "(g) For purposes of this section, registered domestic partners, as defined in Section 297 of the Family Code, have the same rights, protections, and benefits as provided by this section, and are subject to the same responsibilities, obligations, and duties as imposed by this section, as are granted to and imposed upon spouses.",
    "(h) The relief provided by this section shall apply retroactively to liabilities arising prior to January 1, 2008."]
  -- CA:43159.1@RTC43159.1.200734250
  | .ca43159x1 =>
    ["(a) Under regulations prescribed by the board, except for a fee imposed pursuant to Section 105310 of the Health and Safety Code, if:",
    "(1) A tax liability under this part was understated by a failure to file a return required to be filed under this part, by the omission of an amount properly includable therein, or by erroneous deductions or credits claimed on a return, and the understatement of tax liability is attributable to one spouse; or any amount of the tax reported on a return was unpaid and the nonpayment of the reported tax liability is attributable to one spouse.",
    "(2) The other spouse establishes that he or she did not know of, and had no reason to know of, that understatement or nonpayment.",
    "(3) Taking into account whether or not the other spouse significantly benefited directly or indirectly from the understatement or the nonpayment and taking into account all other facts and circumstances, it is inequitable to hold the other spouse liable for the deficiency in tax attributable to that understatement or nonpayment,",
    "then the other spouse shall be relieved of liability for tax (including interest, penalties, and other amounts) to the extent that the liability is attributable to that understatement or nonpayment of tax.",
    "(b) For purposes of this section, the determination of the spouse to whom items of understatement or nonpayment are attributable shall be made without regard to community property laws.",
    "(c) This section shall apply to all calendar months or years subject to the provisions of this part, but shall not apply to any calendar month or year that is more than five years from the final date on the board-issued determination, five years from the return due date for nonpayment on a return, or one year from the first contact with the spouse making a claim under this section; or that has been closed by res judicata, whichever is later.",
    "(d) For purposes of paragraph (2) of subdivision (a), “reason to know” means whether or not a reasonably prudent person would have had reason to know of the understatement or nonpayment.",
    "(e) For purposes of this section, with respect to a failure to file a return or an omission of an item from the return, “attributable to one spouse” may be determined by whether a spouse rendered substantial service as a taxpayer with respect to the taxes administered under this part to which the understatement is attributable. If neither spouse rendered substantial services as a taxpayer, then the attribution of applicable items of understatement shall be treated as community property. An erroneous deduction or credit shall be attributable to the spouse who caused that deduction or credit to be entered on the return.",
    "(f) Under procedures prescribed by the board, if, taking into account all the facts and circumstances, it is inequitable to hold the other spouse liable for any unpaid tax or any deficiency (or any portion of either) attributable to any item for which relief is not available under subdivision (a), the board may relieve the other spouse of that liability.",
    "(g) For purposes of this section, registered domestic partners, as defined in Section 297 of the Family Code, have the same rights, protections, and benefits as provided by this section, and are subject to the same responsibilities, obligations, and duties as imposed by this section, as are granted to and imposed upon spouses.",
    "(h) The relief provided by this section shall apply retroactively to liabilities arising prior to the effective date of this section."]
  -- CA:43159.2@RTC43159.2.200734251
  | .ca43159x2 =>
    ["(a) Under regulations prescribed by the board, with respect to a fee imposed pursuant to Section 105310 of the Health and Safety Code, if:",
    "(1) A fee liability due on a notice of determination or other billing document for collection of the fee under this part was unpaid and the nonpayment of the fee liability is attributable to one spouse.",
    "(2) The other spouse establishes that he or she did not know of, and had no reason to know of, that nonpayment.",
    "(3) Taking into account whether or not the other spouse significantly benefited directly or indirectly from the nonpayment and taking into account all other facts and circumstances, it is inequitable to hold the other spouse liable for the deficiency in the fee attributable to that nonpayment,",
    "then the other spouse shall be relieved of liability for the fee (including interest, penalties, and other amounts) to the extent that the liability is attributable to that nonpayment of the fee.",
    "(b) For purposes of this section, the determination of the spouse to whom items of nonpayment are attributable shall be made without regard to community property laws.",
    "(c) This section shall apply to all calendar years subject to the provisions of this part, but shall not apply to any calendar year that is more than five years from the final date on the board-issued determination or other similar billing document for collection of the fee, five years from the due date for payment on the billing, or one year from the first contact with the spouse making a claim under this section; or that has been closed by res judicata, whichever is later.",
    "(d) For purposes of paragraph (2) of subdivision (a), “reason to know” means whether or not a reasonably prudent person would have had reason to know of the understatement or nonpayment.",
    "(e) For purposes of this section, with respect to a failure to pay a notice of determination or similar billing document for collection of the fee, “attributable to one spouse” may be determined by whether a spouse rendered substantial service as a feepayer with respect to a fee imposed under Section 105310 of the Health and Safety Code to which the nonpayment is attributable. If neither spouse rendered substantial services as a feepayer, then the attribution of the nonpayment shall be treated as community property.",
    "(f) Under procedures prescribed by the board, if, taking into account all the facts and circumstances, it is inequitable to hold the other spouse liable for any unpaid fee or any deficiency (or any portion of either) attributable to any item for which relief is not available under subdivision (a), the board may relieve the other spouse of that liability.",
    "(g) For purposes of this section, registered domestic partners, as defined in Section 297 of the Family Code, have the same rights, protections, and benefits as provided by this section, and are subject to the same responsibilities, obligations, and duties as imposed by this section, as are granted to and imposed upon spouses.",
    "(h) The relief provided by this section shall apply retroactively to liabilities arising prior to the effective date of this section."]
  -- CA:45158@RTC45158.200734252
  | .ca45158 =>
    ["(a) Under regulations prescribed by the board, if:",
    "(1) A fee liability under this part was understated by a failure to file a return required to be filed under this part, by the omission of an amount properly includable therein, or by erroneous deductions or credits claimed on a return, and the understatement of fee liability is attributable to one spouse; or any amount of the fee reported on a return was unpaid and the nonpayment of the reported fee liability is attributable to one spouse.",
    "(2) The other spouse establishes that he or she did not know of, and had no reason to know of, that understatement or nonpayment.",
    "(3) Taking into account whether or not the other spouse significantly benefited directly or indirectly from the understatement or the nonpayment and taking into account all other facts and circumstances, it is inequitable to hold the other spouse liable for the deficiency in fee attributable to that understatement or nonpayment,",
    "then the other spouse shall be relieved of liability for the fee (including interest, penalties, and other amounts) to the extent that the liability is attributable to that understatement or nonpayment of the fee.",
    "(b) For purposes of this section, the determination of the spouse to whom items of understatement or nonpayment are attributable shall be made without regard to community property laws.",
    "(c) This section shall apply to all calendar quarters subject to the provisions of this part, but shall not apply to any calendar quarter that is more than five years from the final date on the board-issued determination, five years from the return due date for nonpayment on a return, or one year from the first contact with the spouse making a claim under this section; or that has been closed by res judicata, whichever is later.",
    "(d) For purposes of paragraph (2) of subdivision (a), “reason to know” means whether or not a reasonably prudent person would have had reason to know of the understatement or nonpayment.",
    "(e) For purposes of this section, with respect to a failure to file a return or an omission of an item from the return, “attributable to one spouse” may be determined by whether a spouse rendered substantial service as an operator of a facility for disposal of solid waste to which the understatement is attributable. If neither spouse rendered substantial services as an operator, then the attribution of applicable items of understatement shall be treated as community property. An erroneous deduction or credit shall be attributable to the spouse who caused that deduction or credit to be entered on the return.",
    "(f) Under procedures prescribed by the board, if, taking into account all the facts and circumstances, it is inequitable to hold the other spouse liable for any unpaid tax or any deficiency (or any portion of either) attributable to any item for which relief is not available under subdivision (a), the board may relieve the other spouse of that liability.",
    "(g) For purposes of this section, registered domestic partners, as defined in Section 297 of the Family Code, have the same rights, protections, and benefits as provided by this section, and are subject to the same responsibilities, obligations, and duties as imposed by this section, as are granted to and imposed upon spouses.",
    "(h) The relief provided by this section shall apply retroactively to liabilities arising prior to the effective date of this section."]
  -- CA:46159@RTC46159.200734253
  | .ca46159 =>
    ["(a) Under regulations prescribed by the board, if:",
    "(1) A fee liability under this part was understated by a failure to file a return required to be filed under this part, by the omission of an amount properly includable therein, or by erroneous deductions or credits claimed on a return, and the understatement of the fee liability is attributable to one spouse; or any amount of the fee reported on a return was unpaid and the nonpayment of the reported fee liability is attributable to one spouse.",
    "(2) The other spouse establishes that he or she did not know of, and had no reason to know of, that understatement or nonpayment.",
    "(3) Taking into account whether or not the other spouse significantly benefited directly or indirectly from the understatement or the nonpayment and taking into account all other facts and circumstances, it is inequitable to hold the other spouse liable for the deficiency in fee attributable to that understatement or nonpayment,",
    "then the other spouse shall be relieved of liability for the fee (including interest, penalties, and other amounts) to the extent that the liability is attributable to that understatement or nonpayment of the fee.",
    "(b) For purposes of this section, the determination of the spouse to whom items of understatement or nonpayment are attributable shall be made without regard to community property laws.",
    "(c) This section shall apply to all calendar months subject to the provisions of this part, but shall not apply to any calendar month that is more than five years from the final date on the board-issued determination, five years from the return due date for nonpayment on a return, or one year from the first contact with the spouse making a claim under this section; or that has been closed by res judicata, whichever is later.",
    "(d) For purposes of paragraph (2) of subdivision (a), “reason to know” means whether or not a reasonably prudent person would have had reason to know of the understatement or nonpayment.",
    "(e) For purposes of this section, with respect to a failure to file a return or an omission of an item from the return, “attributable to one spouse” may be determined by whether a spouse rendered substantial service as an operator of a marine terminal, a pipeline, or a refinery engaged in activities subject to fees under this part to which the understatement is attributable. If neither spouse rendered substantial services as an operator, then the attribution of applicable items of understatement shall be treated as community property. An erroneous deduction or credit shall be attributable to the spouse who caused that deduction or credit to be entered on the return.",
    "(f) Under procedures prescribed by the board, if, taking into account all the facts and circumstances, it is inequitable to hold the other spouse liable for any unpaid fee or any deficiency (or any portion of either) attributable to any item for which relief is not available under subdivision (a), the board may relieve the other spouse of that liability.",
    "(g) For purposes of this section, registered domestic partners, as defined in Section 297 of the Family Code, have the same rights, protections, and benefits as provided by this section, and are subject to the same responsibilities, obligations, and duties as imposed by this section, as are granted to and imposed upon spouses.",
    "(h) The relief provided by this section shall apply retroactively to liabilities arising prior to the effective date of this section."]
  -- CA:50112.6@RTC50112.6.200734254
  | .ca50112x6 =>
    ["(a) Under regulations prescribed by the board, if:",
    "(1) A fee liability under this part was understated by a failure to file a return required to be filed under this part, by the omission of an amount properly includable therein, or by erroneous deductions or credits claimed on a return, and the understatement of the fee liability is attributable to one spouse; or any amount of the fee reported on a return was unpaid and the nonpayment of the reported fee liability is attributable to one spouse.",
    "(2) The other spouse establishes that he or she did not know of, and had no reason to know of, that understatement or nonpayment.",
    "(3) Taking into account whether or not the other spouse significantly benefited directly or indirectly from the understatement or the nonpayment and taking into account all other facts and circumstances, it is inequitable to hold the other spouse liable for the deficiency in the fee attributable to that understatement or nonpayment,",
    "then the other spouse shall be relieved of liability for the fee (including interest, penalties, and other amounts) to the extent that the liability is attributable to that understatement or nonpayment of the fee.",
    "(b) For purposes of this section, the determination of the spouse to whom items of understatement or nonpayment are attributable shall be made without regard to community property laws.",
    "(c) This section shall apply to all calendar quarters subject to the provisions of this part, but shall not apply to any calendar quarter that is more than five years from the final date on the board-issued determination, five years from the return due date for nonpayment on a return, or one year from the first contact with the spouse making a claim under this section; or that has been closed by res judicata, whichever is later.",
    "(d) For purposes of paragraph (2) of subdivision (a), “reason to know” means whether or not a reasonably prudent person would have had reason to know of the understatement or nonpayment.",
    "(e) For purposes of this section, with respect to a failure to file a return or an omission of an item from the return, “attributable to one spouse” may be determined by whether a spouse rendered substantial service as an owner of an underground storage tank containing petroleum that is subject to fees imposed by this part to which the understatement is attributable. If neither spouse rendered substantial services as an owner, then the attribution of applicable items of understatement shall be treated as community property. An erroneous deduction or credit shall be attributable to the spouse who caused that deduction or credit to be entered on the return.",
    "(f) Under procedures prescribed by the board, if, taking into account all the facts and circumstances, it is inequitable to hold the other spouse liable for any unpaid tax or any deficiency (or any portion of either) attributable to any item for which relief is not available under subdivision (a), the board may relieve the other spouse of that liability.",
    "(g) For purposes of this section, registered domestic partners, as defined in Section 297 of the Family Code, have the same rights, protections, and benefits as provided by this section, and are subject to the same responsibilities, obligations, and duties as imposed by this section, as are granted to and imposed upon spouses.",
    "(h) The relief provided by this section shall apply retroactively to liabilities arising prior to the effective date of this section."]
  -- CA:55045.1@RTC55045.1.200734255
  | .ca55045x1 =>
    ["(a) Under regulations prescribed by the board, if:",
    "(1) A tax or fee liability under this part was understated by a failure to file a return required to be filed under this part, by the omission of an amount properly includable therein, or by erroneous deductions or credits claimed on a return, and the understatement of tax or fee liability is attributable to one spouse; or any amount of the tax or fee reported on a return was unpaid and the nonpayment of the reported tax or fee liability is attributable to one spouse, or any amount of the fee due on a notice of determination or similar billing document used for collection of the fee was unpaid and the nonpayment of the fee liability is attributable to one spouse.",
    "(2) The other spouse establishes that he or she did not know of, and had no reason to know of, that understatement or nonpayment.",
    "(3) Taking into account whether or not the other spouse significantly benefited directly or indirectly from the understatement or the nonpayment and taking into account all other facts and circumstances, it is inequitable to hold the other spouse liable for the deficiency in the tax or fee attributable to that understatement or nonpayment,",
    "then the other spouse shall be relieved of liability for the tax or fee (including interest, penalties, and other amounts) to the extent that the liability is attributable to that understatement or nonpayment of tax or fee.",
    "(b) For purposes of this section, the determination of the spouse to whom items of understatement or nonpayment are attributable shall be made without regard to community property laws.",
    "(c) This section shall apply to all calendar months, quarters, or years subject to the provisions of this part, but shall not apply to any calendar month, quarter, or year that is more than five years from the final date on the board-issued determination or similar billing document for collection of the fee, five years from the return due date for nonpayment on a return, or one year from the first contact with the spouse making a claim under this section; or that has been closed by res judicata, whichever is later.",
    "(d) For purposes of paragraph (2) of subdivision (a), “reason to know” means whether or not a reasonably prudent person would have had reason to know of the understatement or nonpayment.",
    "(e) For purposes of this section, with respect to a failure to file a return or an omission of an item from the return, “attributable to one spouse” may be determined by whether a spouse rendered substantial service as a taxpayer or feepayer engaged in an activity or transaction that is subject to a tax or fee administered under this part to which the understatement or nonpayment is attributable. If neither spouse rendered substantial services as a taxpayer or feepayer, then the attribution of applicable items of understatement or nonpayment shall be treated as community property. An erroneous deduction or credit shall be attributable to the spouse who caused that deduction or credit to be entered on the return.",
    "(f) Under procedures prescribed by the board, if, taking into account all the facts and circumstances, it is inequitable to hold the other spouse liable for any unpaid tax or fee or any deficiency (or any portion of either) attributable to any item for which relief is not available under subdivision (a), the board may relieve the other spouse of that liability.",
    "(g) For purposes of this section, registered domestic partners, as defined in Section 297 of the Family Code, have the same rights, protections, and benefits as provided by this section, and are subject to the same responsibilities, obligations, and duties as imposed by this section, as are granted to and imposed upon spouses.",
    "(h) The relief provided by this section shall apply retroactively to liabilities arising prior to the effective date of this section."]
  -- CA:60210.5@RTC60210.5.200734256
  | .ca60210x5 =>
    ["(a) Under regulations prescribed by the board, if:",
    "(1) A tax liability under this part was understated by a failure to file a return required to be filed under this part, by the omission of an amount properly includable therein, or by erroneous deductions or credits claimed on a return, and the understatement of tax liability is attributable to one spouse; or any amount of the tax reported on a return was unpaid and the nonpayment of the reported tax liability is attributable to one spouse.",
    "(2) The other spouse establishes that he or she did not know of, and had no reason to know of, that understatement or nonpayment.",
    "(3) Taking into account whether or not the other spouse significantly benefited directly or indirectly from the understatement or the nonpayment and taking into account all other facts and circumstances, it is inequitable to hold the other spouse liable for the deficiency in tax attributable to that understatement or nonpayment,",
    "then the other spouse shall be relieved of liability for tax (including interest, penalties, and other amounts) to the extent that the liability is attributable to that understatement or nonpayment of tax.",
    "(b) For purposes of this section, the determination of the spouse to whom items of understatement or nonpayment are attributable shall be made without regard to community property laws.",
    "(c) This section shall apply to all calendar months or quarters subject to the provisions of this part, but shall not apply to any calendar month or quarter that is more than five years from the final date on the board-issued determination, five years from the return due date for nonpayment on a return, or one year from the first contact with the spouse making a claim under this section; or that has been closed by res judicata, whichever is later.",
    "(d) For purposes of paragraph (2) of subdivision (a), “reason to know” means whether or not a reasonably prudent person would have had reason to know of the understatement or nonpayment.",
    "(e) For purposes of this section, with respect to a failure to file a return or an omission of an item from the return, “attributable to one spouse” may be determined by whether a spouse rendered substantial service as a supplier entering, removing, or selling taxable diesel fuel, an interstate user, an exempt bus operator, or a highway vehicle operator using taxable diesel fuel to which the understatement is attributable. If neither spouse rendered substantial services as a supplier, interstate user, exempt bus operator, or highway vehicle operator, then the attribution of applicable items of understatement shall be treated as community property. An erroneous deduction or credit shall be attributable to the spouse who caused that deduction or credit to be entered on the return.",
    "(f) Under procedures prescribed by the board, if, taking into account all the facts and circumstances, it is inequitable to hold the other spouse liable for any unpaid tax or any deficiency (or any portion of either) attributable to any item for which relief is not available under subdivision (a), the board may relieve the other spouse of that liability.",
    "(g) For purposes of this section, registered domestic partners, as defined in Section 297 of the Family Code, have the same rights, protections, and benefits as provided by this section, and are subject to the same responsibilities, obligations, and duties as imposed by this section, as are granted to and imposed upon spouses.",
    "(h) The relief provided by this section shall apply retroactively to liabilities arising prior to the effective date of this section."]
  -- CA:6456@RTC6456.200010521
  | .ca6456 =>
    ["(a) Under regulations prescribed by the board, if:",
    "(1) A tax liability under this part was understated by a failure to file a return required to be filed under this part, by the omission of an amount properly includable therein, or by erroneous deductions or credits claimed on a return, and the understatement of tax liability is attributable to one spouse; or any amount of the tax reported on a return was unpaid and the nonpayment of the reported tax liability is attributable to one spouse,",
    "(2) The other spouse establishes that he or she did not know of, and had no reason to know of, that understatement or nonpayment, and",
    "(3) Taking into account whether or not the other spouse significantly benefited directly or indirectly from the understatement or the nonpayment and taking into account all other facts and circumstances, it is inequitable to hold the other spouse liable for the deficiency in tax attributable to that understatement or nonpayment,",
    "then the other spouse shall be relieved of liability for tax (including interest, penalties, and other amounts) to the extent that the liability is attributable to that understatement or nonpayment of tax.",
    "(b) For purposes of this section, the determination of the spouse to whom items of understatement or nonpayment are attributable shall be made without regard to community property laws.",
    "(c) This section shall apply to all calendar quarters subject to the provisions of this part, but shall not apply to any calendar quarter that is more than five years from the final date on the board-issued determination, five years from the return due date for nonpayment on a return, or one year from the first contact with the spouse making a claim under this section; or that has been closed by res judicata, whichever is later.",
    "(d) For purposes of paragraph (2) of subdivision (a), “reason to know” means whether or not a reasonably prudent person would have had reason to know of the understatement or nonpayment.",
    "(e) For purposes of this section, with respect to a failure to file a return or an omission of an item from the return, “attributable to one spouse” may be determined by whether a spouse rendered substantial service as a retailer of taxable items to which the understatement is attributable. If neither spouse rendered substantial services as a retailer, then the attribution of applicable items of understatement shall be treated as community property. An erroneous deduction or credit shall be attributable to the spouse who caused that deduction or credit to be entered on the return.",
    "(f) Under procedures prescribed by the board, if, taking into account all the facts and circumstances, it is inequitable to hold the other spouse liable for any unpaid tax or any deficiency (or any portion of either) attributable to any item for which relief is not available under subdivision (a), the board may relieve the other spouse of that liability."]
  -- CA:7657.5@RTC7657.5.200734233
  | .ca7657x5 =>
    ["(a) Under regulations prescribed by the board, if:",
    "(1) A tax liability under this part was understated by a failure to file a return required to be filed under this part, by the omission of an amount properly includable therein, or by erroneous deductions or credits claimed on a return, and the understatement of tax liability is attributable to one spouse; or any amount of the tax reported on a return was unpaid and the nonpayment of the reported tax liability is attributable to one spouse.",
    "(2) The other spouse establishes that he or she did not know of, and had no reason to know of, that understatement or nonpayment.",
    "(3) Taking into account whether or not the other spouse significantly benefited directly or indirectly from the understatement or the nonpayment and taking into account all other facts and circumstances, it is inequitable to hold the other spouse liable for the deficiency in tax attributable to that understatement or nonpayment,",
    "then the other spouse shall be relieved of liability for tax (including interest, penalties, and other amounts) to the extent that the liability is attributable to that understatement or nonpayment of tax.",
    "(b) For purposes of this section, the determination of the spouse to whom items of understatement or nonpayment are attributable shall be made without regard to community property laws.",
    "(c) This section shall apply to all calendar months subject to the provisions of this part, but shall not apply to any calendar month that is more than five years from the final date on the board-issued determination, five years from the return due date for nonpayment on a return, or one year from the first contact with the spouse making a claim under this section; or that has been closed by res judicata, whichever is later.",
    "(d) For purposes of paragraph (2) of subdivision (a), “reason to know” means whether or not a reasonably prudent person would have had reason to know of the understatement or nonpayment.",
    "(e) For purposes of this section, with respect to a failure to file a return or an omission of an item from the return, “attributable to one spouse” may be determined by whether a spouse rendered substantial service as a supplier entering, removing, or selling taxable motor vehicle fuel or an aircraft jet fuel dealer selling or using taxable aircraft jet fuel to which the understatement is attributable. If neither spouse rendered substantial services as a supplier or aircraft jet fuel dealer, then the attribution of applicable items of understatement shall be treated as community property. An erroneous deduction or credit shall be attributable to the spouse who caused that deduction or credit to be entered on the return.",
    "(f) Under procedures prescribed by the board, if, taking into account all the facts and circumstances, it is inequitable to hold the other spouse liable for any unpaid tax or any deficiency (or any portion of either) attributable to any item for which relief is not available under subdivision (a), the board may relieve the other spouse of that liability.",
    "(g) For purposes of this section, registered domestic partners, as defined in Section 297 of the Family Code, have the same rights, protections, and benefits as provided by this section, and are subject to the same responsibilities, obligations, and duties as imposed by this section, as are granted to and imposed upon spouses.",
    "(h) The relief provided by this section shall apply retroactively to liabilities arising prior to the effective date of this section."]
  -- CA:8880@RTC8880.200734235
  | .ca8880 =>
    ["(a) Under regulations prescribed by the board, if:",
    "(1) A tax liability under this part was understated by a failure to file a return required to be filed under this part, by the omission of an amount properly includable therein, or by erroneous deductions or credits claimed on a return, and the understatement of tax liability is attributable to one spouse; or any amount of the tax reported on a return was unpaid and the nonpayment of the reported tax liability is attributable to one spouse.",
    "(2) The other spouse establishes that he or she did not know of, and had no reason to know of, that understatement or nonpayment.",
    "(3) Taking into account whether or not the other spouse significantly benefited directly or indirectly from the understatement or the nonpayment and taking into account all other facts and circumstances, it is inequitable to hold the other spouse liable for the deficiency in tax attributable to that understatement or nonpayment,",
    "then the other spouse shall be relieved of liability for tax (including interest, penalties, and other amounts) to the extent that the liability is attributable to that understatement or nonpayment of tax.",
    "(b) For purposes of this section, the determination of the spouse to whom items of understatement or nonpayment are attributable shall be made without regard to community property laws.",
    "(c) This section shall apply to all calendar quarters subject to the provisions of this part, but shall not apply to any calendar quarter that is more than five years from the final date on the board-issued determination, five years from the return due date for nonpayment on a return, or one year from the first contact with the spouse making a claim under this section; or that has been closed by res judicata, whichever is later.",
    "(d) For purposes of paragraph (2) of subdivision (a), “reason to know” means whether or not a reasonably prudent person would have had reason to know of the understatement or nonpayment.",
    "(e) For purposes of this section, with respect to a failure to file a return or an omission of an item from the return, “attributable to one spouse” may be determined by whether a spouse rendered substantial service as a user using taxable fuel or a vendor selling taxable fuel to which the understatement is attributable. If neither spouse rendered substantial services as a user or a vendor, then the attribution of applicable items of understatement shall be treated as community property. An erroneous deduction or credit shall be attributable to the spouse who caused that deduction or credit to be entered on the return.",
    "(f) Under procedures prescribed by the board, if, taking into account all the facts and circumstances, it is inequitable to hold the other spouse liable for any unpaid tax or any deficiency (or any portion of either) attributable to any item for which relief is not available under subdivision (a), the board may relieve the other spouse of that liability.",
    "(g) For purposes of this section, registered domestic partners, as defined in Section 297 of the Family Code, have the same rights, protections, and benefits as provided by this section, and are subject to the same responsibilities, obligations, and duties as imposed by this section, as are granted to and imposed upon spouses.",
    "(h) The relief provided by this section shall apply retroactively to liabilities arising prior to the effective date of this section."]
  -- CA:11453@RTC11453.2000105220.5
  | .ca11453 =>
    ["(a) Notwithstanding Article 7 (commencing with Section 706.151) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure, if the board determines upon receiving information from a person liable for any amount under this part that the person’s employer withheld earnings for taxes pursuant to Section 11452 and failed to remit the withheld earnings to the board, the employer shall be liable for the amount not remitted. The board’s determination shall be based on payroll documents or other substantiating evidence furnished by the person liable for the tax.",
    "(b) Upon its determination, the board shall mail notice to the employer at its last known address that upon failure to remit the withheld earnings to the board within 15 days of the date of its notice to the employer, the employer shall be liable for that amount which was withheld and not remitted.",
    "(c) If the employer fails to remit the amount withheld to the board upon notice, that amount for which the employer is liable shall be determined, collected, and paid as though it were a tax deficiency. The amount may be assessed at any time prior to seven years from the first day that the unremitted amount, in the aggregate, was first withheld. Interest shall accrue on that amount from the first day that the unremitted amount, in the aggregate, was first withheld.",
    "(d) When the determination against the employer is final and due and payable, the person’s account shall be immediately credited with an amount equal to that determined amount as though it were a payment received by the board on the first date that the unremitted amount, in the aggregate, was first withheld by the employer.",
    "(e) Collection against the person liable for the tax is stayed for both the following amount and period:",
    "(1) An amount equal to the amount determined by the board under subdivision (a).",
    "(2) The earlier of the time the credit is applied to the person’s account pursuant to subdivision (d) or the determination against the employer is withdrawn or revised and the person is notified by the board thereof.",
    "(f) If under this section an amount that was withheld and not remitted to the board is final and due and payable by the employer and credited to the person’s account, this remedy shall be the exclusive remedy for the person to recover that amount from the employer.",
    "(g) This section shall apply to determinations made by the board on or after the effective date of the act adding this section."]
  -- CA:30316@RTC30316.2000105224
  | .ca30316 =>
    ["(a) Notwithstanding Article 7 (commencing with Section 706.151) of Chapter 5 of Title 9 of Part 2 of the Code of Civil Procedure, if the board determines upon receiving information from a distributor or other person liable for any amount under this part that the person’s employer withheld earnings for taxes pursuant to Section 30315 and failed to remit the withheld earnings to the board, the employer shall be liable for the amount not remitted. The board’s determination shall be based on payroll documents or other substantiating evidence furnished by the person liable for the tax.",
    "(b) Upon its determination, the board shall mail notice to the employer at its last known address that upon failure to remit the withheld earnings to the board within 15 days of the date of its notice to the employer, the employer shall be liable for that amount which was withheld and not remitted.",
    "(c) If the employer fails to remit the amount withheld to the board upon notice, that amount for which the employer is liable shall be determined, collected, and paid as though it were a tax deficiency. The amount may be assessed at any time prior to seven years from the first day that the unremitted amount, in the aggregate, was first withheld. Interest shall accrue on that amount from the first day that the unremitted amount, in the aggregate was first withheld.",
    "(d) When the determination against the employer is final and due and payable, the person’s account shall be immediately credited with an amount equal to that determined amount as though it were a payment received by the board on the first date that the unremitted amount, in the aggregate, was first withheld by the employer.",
    "(e) Collection against the person liable for the tax is stayed for both the following amount and period:",
    "(1) An amount equal to the amount determined by the board under subdivision (a).",
    "(2) The earlier of the time the credit is applied to the person’s account pursuant to subdivision (d) or the determination against the employer is withdrawn or revised and the person is notified by the board thereof.",
    "(f) If under this section an amount that was withheld and not remitted to the board is final and due and payable by the employer and credited to the person’s account, this remedy shall be the exclusive remedy for the person to recover that amount from the employer.",
    "(g) This section shall apply to determinations made by the board on or after the effective date of the act adding this section."]
  -- CA:32387.5@RTC32387.5.2000105232
  | .ca32387x5 =>
    ["(a) Notwithstanding Article 7 (commencing with Section 706.151) of Chapter 5 of Title 9 of Part 2 of the Code of Civil Procedure, if the board determines upon receiving information from a manufacturer or other person liable for any amount under this part that the person’s employer withheld earnings for taxes pursuant to Section 32387 and failed to remit the withheld earnings to the board, the employer shall be liable for the amount not remitted. The board’s determination shall be based on payroll documents or other substantiating evidence furnished by the person liable for the tax.",
    "(b) Upon its determination, the board shall mail notice to the employer at its last known address that upon failure to remit the withheld earnings to the board within 15 days of the date of its notice to the employer, the employer shall be liable for that amount which was withheld and not remitted.",
    "(c) If the employer fails to remit the amount withheld to the board upon notice, that amount for which the employer is liable shall be determined, collected, and paid as though it were a tax deficiency. The amount may be assessed at any time prior to seven years from the first day that the unremitted amount, in the aggregate, was first withheld. Interest shall accrue on that amount from the first day that the unremitted amount, in the aggregate, was first withheld.",
    "(d) When the determination against the employer is final and due and payable, the person’s account shall be immediately credited with an amount equal to that determined amount as though it were a payment received by the board on the first date that the unremitted amount, in the aggregate, was first withheld by the employer.",
    "(e) Collection against the person liable for the tax is stayed for both the following amount and period:",
    "(1) An amount equal to the amount determined by the board under subdivision (a).",
    "(2) The earlier of the time the credit is applied to the person’s account pursuant to subdivision (d) or the determination against the employer is withdrawn or revised and the person is notified by the board thereof.",
    "(f) If under this section an amount that was withheld and not remitted to the board is final and due and payable by the employer and credited to the person’s account, this remedy shall be the exclusive remedy for the person to recover that amount from the employer.",
    "(g) This section shall apply to determinations made by the board on or after the effective date of the act adding this section."]
  -- CA:38503.5@RTC38503.5.2000105237.7
  | .ca38503x5 =>
    ["(a) Notwithstanding Article 7 (commencing with Section 706.151) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure, if the board determines upon receiving information from a person liable for any amount under this part that the person’s employer withheld earnings for taxes pursuant to Section 38503 and failed to remit the withheld earnings to the board, the employer shall be liable for the amount not remitted. The board’s determination shall be based on payroll documents or other substantiating evidence furnished by the person liable for the tax.",
    "(b) Upon its determination, the board shall mail notice to the employer at its last known address that upon failure to remit the withheld earnings to the board within 15 days of the date of its notice to the employer, the employer shall be liable for that amount which was withheld and not remitted.",
    "(c) If the employer fails to remit the amount withheld to the board upon notice, that amount for which the employer is liable shall be determined, collected, and paid as though it were a tax deficiency. The amount may be assessed at any time prior to seven years from the first day that the unremitted amount, in the aggregate, was first withheld. Interest shall accrue on that amount from the first day that the unremitted amount, in the aggregate, was first withheld.",
    "(d) When the determination against the employer is final and due and payable, the person’s account shall be immediately credited with an amount equal to that determined amount as though it were a payment received by the board on the first date that the unremitted amount, in the aggregate, was first withheld by the employer.",
    "(e) Collection against the person liable for the tax is stayed for both the following amount and period:",
    "(1) An amount equal to the amount determined by the board under subdivision (a).",
    "(2) The earlier of the time the credit is applied to the person’s account pursuant to subdivision (d) or the determination against the employer is withdrawn or revised and the person is notified by the board thereof.",
    "(f) If under this section an amount that was withheld and not remitted to the board is final and due and payable by the employer and credited to the person’s account, this remedy shall be the exclusive remedy for the person to recover that amount from the employer.",
    "(g) This section shall apply to determinations made by the board on or after the effective date of the act adding this section."]
  -- CA:40156@RTC40156.2000105243
  | .ca40156 =>
    ["(a) Notwithstanding Article 7 (commencing with Section 706.151) of Chapter 5 of Title 9 of Part 2 of the Code of Civil Procedure, if the board determines upon receiving information from a user or other person liable for any amount under this part that the person’s employer withheld earnings for taxes pursuant to Section 40155 and failed to remit the withheld earnings to the board, the employer shall be liable for the amount not remitted. The board’s determination shall be based on payroll documents or other substantiating evidence furnished by the person liable for the tax.",
    "(b) Upon its determination, the board shall mail notice to the employer at its last known address that upon failure to remit the withheld earnings to the board within 15 days of the date of its notice to the employer, the employer shall be liable for that amount which was withheld and not remitted.",
    "(c) If the employer fails to remit the amount withheld to the board upon notice, that amount for which the employer is liable shall be determined, collected, and paid as though it were a tax deficiency. The amount may be assessed at any time prior to seven years from the first day that the unremitted amount, in the aggregate, was first withheld. Interest shall accrue on that amount from the first day that the unremitted amount, in the aggregate, was first withheld.",
    "(d) When the determination against the employer is final and due and payable, the person’s account shall be immediately credited with an amount equal to that determined amount as though it were a payment received by the board on the first date that the unremitted amount, in the aggregate, was first withheld by the employer.",
    "(e) Collection against the person liable for the tax is stayed for both the following amount and period:",
    "(1) An amount equal to the amount determined by the board under subdivision (a).",
    "(2) The earlier of the time the credit is applied to the person’s account pursuant to subdivision (d) or the determination against the employer is withdrawn or revised and the person is notified by the board thereof.",
    "(f) If under this section an amount that was withheld and not remitted to the board is final and due and payable by the employer and credited to the person’s account, this remedy shall be the exclusive remedy for the person to recover that amount from the employer.",
    "(g) This section shall apply to determinations made by the board on or after the effective date of the act adding this section."]
  -- CA:41123.6@RTC41123.6.2021432120
  | .ca41123x6 =>
    ["(a) Notwithstanding Article 7 (commencing with Section 706.151) of Chapter 5 of Title 9 of Part 2 of the Code of Civil Procedure, if the department determines upon receiving information from any person liable for any amount under this part that the person’s employer withheld earnings for surcharges pursuant to Section 41123.5 and failed to remit the withheld earnings to the department, the employer shall be liable for the amount not remitted. The department’s determination shall be based on payroll documents or other substantiating evidence furnished by the person liable for the surcharge.",
    "(b) Upon its determination, the department shall mail notice to the employer at its last known address that upon failure to remit the withheld earnings to the department within 15 days of the date of its notice to the employer, the employer shall be liable for that amount which was withheld and not remitted.",
    "(c) If the employer fails to remit the amount withheld to the department upon notice, that amount for which the employer is liable shall be determined, collected, and paid as though it were a surcharge deficiency. The amount may be assessed at any time prior to seven years from the first day that the unremitted amount, in the aggregate, was first withheld. Interest shall accrue on that amount from the first day that the unremitted amount, in the aggregate, was first withheld.",
    "(d) When the determination against the employer is final and due and payable, the person’s account shall be immediately credited with an amount equal to that determined amount as though it were a payment received by the department on the first date that the unremitted amount, in the aggregate, was first withheld by the employer.",
    "(e) Collection against the person liable for the surcharge is stayed for both the following amount and period:",
    "(1) An amount equal to the amount determined by the department under subdivision (a).",
    "(2) The earlier of the time the credit is applied to the person’s account pursuant to subdivision (d) or the determination against the employer is withdrawn or revised and the person is notified by the department thereof.",
    "(f) If under this section, an amount that was withheld and not remitted to the department is final and due and payable by the employer and credited to the person’s account, this remedy shall be the exclusive remedy for the person to recover that amount from the employer.",
    "(g) This section shall apply to determinations made by the department on or after the effective date of the act adding this section."]
  -- CA:43444.3@RTC43444.3.2000105258
  | .ca43444x3 =>
    ["(a) Notwithstanding Article 7 (commencing with Section 706.151) of Chapter 5 of Title 9 of Part 2 of the Code of Civil Procedure, if the board determines upon receiving information from a feepayer or other person liable for any amount under this part that the person’s employer withheld earnings for taxes pursuant to Section 43444.2 and failed to remit the withheld earnings to the board, the employer shall be liable for the amount not remitted. The board’s determination shall be based on payroll documents or other substantiating evidence furnished by the person liable for the tax.",
    "(b) Upon its determination, the board shall mail notice to the employer at its last known address that upon failure to remit the withheld earnings to the board within 15 days of the date of its notice to the employer, the employer shall be liable for that amount which was withheld and not remitted.",
    "(c) If the employer fails to remit the amount withheld to the board upon notice, that amount for which the employer is liable shall be determined, collected, and paid as though it were a tax deficiency. The amount may be assessed at any time prior to seven years from the first day that the unremitted amount, in the aggregate, was first withheld. Interest shall accrue on that amount from the first day that the unremitted amount, in the aggregate, was first withheld.",
    "(d) When the determination against the employer is final and due and payable, the person’s account shall be immediately credited with an amount equal to that determined amount as though it were a payment received by the board on the first date that the unremitted amount, in the aggregate, was first withheld by the employer.",
    "(e) Collection against the person liable for the tax is stayed for both the following amount and period:",
    "(1) An amount equal to the amount determined by the board under subdivision (a).",
    "(2) The earlier of the time the credit is applied to the person’s account pursuant to subdivision (d) or the determination against the employer is withdrawn or revised and the person is notified by the board thereof.",
    "(f) If under this section an amount that was withheld and not remitted to the board is final and due and payable by the employer and credited to the person’s account, this remedy shall be the exclusive remedy for the person to recover that amount from the employer.",
    "(g) This section shall apply to determinations made by the board on or after the effective date of the act adding this section."]
  -- CA:45605.5@RTC45605.5.2000105266
  | .ca45605x5 =>
    ["(a) Notwithstanding Article 7 (commencing with Section 706.151) of Chapter 5 of Title 9 of Part 2 of the Code of Civil Procedure, if the board determines upon receiving information from a feepayer or other person liable for any amount under this part that the person’s employer withheld earnings for taxes pursuant to Section 45605 and failed to remit the withheld earnings to the board, the employer shall be liable for the amount not remitted. The board’s determination shall be based on payroll documents or other substantiating evidence furnished by the person liable for the tax.",
    "(b) Upon its determination, the board shall mail notice to the employer at its last known address that upon failure to remit the withheld earnings to the board within 15 days of the date of its notice to the employer, the employer shall be liable for that amount which was withheld and not remitted.",
    "(c) If the employer fails to remit the amount withheld to the board upon notice, that amount for which the employer is liable shall be determined, collected, and paid as though it were a tax deficiency. The amount may be assessed at any time prior to seven years from the first date that the unremitted amount, in the aggregate, was first withheld. Interest shall accrue on that amount from the first day that the unremitted amount, in the aggregate, was first withheld.",
    "(d) When the determination against the employer is final and due and payable, the person’s account shall be immediately credited with an amount equal to that determined amount as though it were a payment received by the board on the first date that the unremitted amount, in the aggregate, was first withheld by the employer.",
    "(e) Collection against the person liable for the tax is stayed for both the following amount and period:",
    "(1) An amount equal to the amount determined by the board under subdivision (a).",
    "(2) The earlier of the time the credit is applied to the person’s account pursuant to subdivision (d) or the determination against the employer is withdrawn or revised and the person is notified by the board thereof.",
    "(f) If under this section an amount that was withheld and not remitted to the board is final and due and payable by the employer and credited to the person’s account, this remedy shall be the exclusive remedy for the person to recover that amount from the employer.",
    "(g) This section shall apply to determinations made by the board on or after the effective date of the act adding this section."]
  -- CA:46407@RTC46407.2000105274
  | .ca46407 =>
    ["(a) Notwithstanding Article 7 (commencing with Section 706.151) of Chapter 5 of Title 9 of Part 2 of the Code of Civil Procedure, if the board determines, upon receiving information from a fee payer or other person liable for any amount under this part, that the person’s employer withheld earnings for taxes pursuant to Section 46406 and failed to remit the withheld earnings to the board, the employer shall be liable for the amount not remitted. The board’s determination shall be based on payroll documents or other substantiating evidence furnished by the person liable for the tax.",
    "(b) Upon its determination, the board shall mail notice to the employer at its last known address that upon failure to remit the withheld earnings to the board within 15 days of the date of its notice to the employer, the employer shall be liable for that amount which was withheld and not remitted.",
    "(c) If the employer fails to remit the amount withheld to the board upon notice, that amount for which the employer is liable shall be determined, collected, and paid as though it were a tax deficiency. The amount may be assessed at any time prior to seven years from the first day that the unremitted amount, in the aggregate, was first withheld. Interest shall accrue on that amount from the first day that the unremitted amount, in the aggregate, was first withheld.",
    "(d) When the determination against the employer is final and due and payable, the person’s account shall be immediately credited with an amount equal to that determined amount as though it were a payment received by the board on the first date that the unremitted amount, in the aggregate, was first withheld by the employer.",
    "(e) Collection against the person liable for the tax is stayed for both the following amount and period:",
    "(1) An amount equal to the amount determined by the board under subdivision (a).",
    "(2) The earlier of the time the credit is applied to the person’s account pursuant to subdivision (d) or the determination against the employer is withdrawn or revised and the person is notified by the board thereof.",
    "(f) If under this section an amount that was withheld and not remitted to the board is final and due and payable by the employer and credited to the person’s account, this remedy shall be the exclusive remedy for the person to recover that amount from the employer.",
    "(g) This section shall apply to determinations made by the board on or after the effective date of the act adding this section."]
  -- CA:50136.5@RTC50136.5.2000105282
  | .ca50136x5 =>
    ["(a) Notwithstanding Article 7 (commencing with Section 706.151) of Chapter 5 of Title 9 of Part 2 of the Code of Civil Procedure, if the board determines upon receiving information from a feepayer or other person liable for any amount under this part that the person’s employer withheld earnings for taxes pursuant to Section 50136 and failed to remit the withheld earnings to the board, the employer shall be liable for the amount not remitted. The board’s determination shall be based on payroll documents or other substantiating evidence furnished by the person liable for the tax.",
    "(b) Upon its determination, the board shall mail notice to the employer at its last known address that upon failure to remit the withheld earnings to the board within 15 days of the date of its notice to the employer, the employer shall be liable for that amount which was withheld and not remitted.",
    "(c) If the employer fails to remit the amount withheld to the board upon notice, that amount for which the employer is liable shall be determined, collected, and paid as though it were a tax deficiency. The amount may be assessed at any time prior to seven years from the first day that the unremitted amount, in the aggregate, was first withheld. Interest shall accrue on that amount from the first day that the unremitted amount, in the aggregate, was first withheld.",
    "(d) When the determination against the employer is final and due and payable, the person’s account shall be immediately credited with an amount equal to that determined amount as though it were a payment received by the board on the first date that the unremitted amount, in the aggregate, was first withheld by the employer.",
    "(e) Collection against the person liable for the tax is stayed for both the following amount and period:",
    "(1) An amount equal to the amount determined by the board under subdivision (a).",
    "(2) The earlier of the time the credit is applied to the person’s account pursuant to subdivision (d) or the determination against the employer is withdrawn or revised and the person is notified by the board thereof.",
    "(f) If under this section an amount that was withheld and not remitted to the board is final and due and payable by the employer and credited to the person’s account, this remedy shall be the exclusive remedy for the person to recover that amount from the employer.",
    "(g) This section shall apply to determinations made by the board on or after the effective date of the act adding this section."]
  -- CA:55205.5@RTC55205.5.2000105290
  | .ca55205x5 =>
    ["(a) Notwithstanding Article 7 (commencing with Section 706.151) of Chapter 5 of Title 9 of Part 2 of the Code of Civil Procedure, if the board determines upon receiving information from a fee payer or other person liable for any amount under this part that the person’s employer withheld earnings for taxes pursuant to Section 55205 and failed to remit the withheld earnings to the board, the employer shall be liable for the amount not remitted. The board’s determination shall be based on payroll documents or other substantiating evidence furnished by the person liable for the tax.",
    "(b) Upon its determination, the board shall mail notice to the employer at its last known address that upon failure to remit the withheld earnings to the board within 15 days of the date of its notice to the employer, the employer shall be liable for that amount which was withheld and not remitted.",
    "(c) If the employer fails to remit the amount withheld to the board upon notice, that amount for which the employer is liable shall be determined, collected, and paid as though it were a tax deficiency. The amount may be assessed at any time prior to seven years from the first day that the unremitted amount, in the aggregate, was first withheld. Interest shall accrue on that amount from the first day that the unremitted amount, in the aggregate, was first withheld.",
    "(d) When the determination against the employer is final and due and payable, the person’s account shall be immediately credited with an amount equal to that determined amount as though it were a payment received by the board on the first date that the unremitted amount, in the aggregate, was first withheld by the employer.",
    "(e) Collection against the person liable for the tax is stayed for both the following amount and period:",
    "(1) An amount equal to the amount determined by the board under subdivision (a).",
    "(2) The earlier of the time the credit is applied to the person’s account pursuant to subdivision (d) or the determination against the employer is withdrawn or revised and the person is notified by the board thereof.",
    "(f) If under this section an amount that was withheld and not remitted to the board is final and due and payable by the employer and credited to the person’s account, this remedy shall be the exclusive remedy for the person to recover that amount from the employer.",
    "(g) This section shall apply to determinations made by the board on or after the effective date of the act adding this section."]
  -- CA:60408@RTC60408.2000105298
  | .ca60408 =>
    ["(a) Notwithstanding Article 7 (commencing with Section 706.151) of Chapter 5 of Title 9 of Part 2 of the Code of Civil Procedure, if the board determines receiving information from a supplier or other person liable for any amount under this part that the person’s employer withheld earnings for taxes pursuant Section 60407 and failed to remit the withheld earnings to the board, the employer shall be liable for the amount not remitted. The board’s determination shall be based on payroll documents or other substantiating evidence furnished by the person liable for the tax.",
    "(b) Upon its determination, the board shall mail notice to the employer at its last known address that upon failure to remit the withheld earnings to the board within 15 days of the date of its notice to the employer, the employer shall be liable for that amount which was withheld and not remitted.",
    "(c) If the employer fails to remit the amount withheld to the board upon notice, that amount for which the employer is liable shall be determined, collected, and paid as though it were a tax deficiency. The amount may be assessed at any time prior to seven years from the first day that the unremitted amount, in the aggregate, was first withheld. Interest shall accrue on that amount from the first day that the unremitted amount, in the aggregate, was first withheld.",
    "(d) When the determination against the employer is final and due and payable, the person’s account shall be immediately credited with an amount equal to that determined amount as though it were a payment received by the board on the first date that the unremitted amount, in the aggregate, was first withheld by the employer.",
    "(e) Collection against the person liable for the tax is stayed for both the following amount and period:",
    "(1) An amount equal to the amount determined by the board under subdivision (a).",
    "(2) The earlier of the time the credit is applied to the person’s account pursuant to subdivision (d) or the determination against the employer is withdrawn or revised and the person is notified by the board thereof.",
    "(f) If under this section an amount that was withheld and not remitted to the board is final and due and payable by the employer and credited to the person’s account, this remedy shall be the exclusive remedy for the person to recover that amount from the employer.",
    "(g) This section shall apply to determinations made by the board on or after the effective date of the act adding this section."]
  -- CA:6704@RTC6704.200010523
  | .ca6704 =>
    ["(a) Notwithstanding Article 7 (commencing with Section 706.151) of Chapter 5 of Title 9 of Part 2 of the Code of Civil Procedure, if the board determines upon receiving information from a retailer or other person liable for any amount under this part that the person’s employer withheld earnings for taxes pursuant to Section 6703 and failed to remit the withheld earnings to the board, the employer shall be liable for the amount not remitted. The board’s determination shall be based on payroll documents or other substantiating evidence furnished by the person liable for the tax.",
    "(b) Upon its determination, the board shall mail notice to the employer at its last known address that upon failure to remit the withheld earnings to the board within 15 days of the date of its notice to the employer, the employer shall be liable for that amount which was withheld and not remitted.",
    "(c) If the employer fails to remit the amount withheld to the board upon notice, that amount for which the employer is liable shall be determined, collected, and paid as though it were a tax deficiency. The amount may be assessed at any time prior to seven years from the first day that the unremitted amount, in the aggregate, was first withheld. Interest shall accrue on that amount from the first day that the unremitted amount, in the aggregate, was first withheld.",
    "(d) When the determination against the employer is final and due and payable, the person’s account shall be immediately credited with an amount equal to that determined amount as though it were a payment received by the board on the first date that the unremitted amount, in the aggregate, was first withheld by the employer.",
    "(e) Collection against the person liable for the tax is stayed for both the following amount and period:",
    "(1) An amount equal to the amount determined by the board under subdivision (a).",
    "(2) The earlier of the time the credit is applied to the person’s account pursuant to subdivision (d) or the determination against the employer is withdrawn or revised and the person is notified by the board thereof.",
    "(f) If under this section an amount that was withheld and not remitted to the board is final and due and payable by the employer and credited to the person’s account, this remedy shall be the exclusive remedy for the person to recover that amount from the employer.",
    "(g) This section shall apply to determinations made by the board on or after the effective date of the act adding this section."]
  -- CA:8958@RTC8958.2000105214
  | .ca8958 =>
    ["(a) Notwithstanding Article 7 (commencing with Section 706.151) of Chapter 5 of Title 9 of Part 2 of the Code of Civil Procedure, if the board determines upon receiving information from a user or other person liable for any amount under this part that the person’s employer withheld earnings for tax as pursuant to Section 8957 and failed to remit the withheld earnings to the board, the employer shall be liable for the amount not remitted. The board’s determination shall be based on payroll documents or other substantiating evidence furnished by the person liable for the tax.",
    "(b) Upon its determination, the board shall mail notice to the employer at its last known address that upon failure to remit the withheld earnings to the board within 15 days of the date of its notice to the employer, the employer shall be liable for that amount which was withheld and not remitted.",
    "(c) If the employer fails to remit the amount withheld to the board upon notice, that amount for which the employer is liable shall be determined, collected, and paid as though it were a tax deficiency. The amount may be assessed at any time prior to seven years from the first day that the unremitted amount, in the aggregate, was first withheld. Interest shall accrue on that amount from the first day that the unremitted amount, in the aggregate, was first withheld.",
    "(d) When the determination against the employer is final and due and payable, the person’s account shall be immediately credited with an amount equal to that determined amount as though it were a payment received by the board on the first date that the unremitted amount, in the aggregate, was first withheld by the employer.",
    "(e) Collection against the person liable for the tax is stayed for both the following amount and period:",
    "(1) An amount equal to the amount determined by the board under subdivision (a).",
    "(2) The earlier of the time the credit is applied to the person’s account pursuant to subdivision (d) or the determination against the employer is withdrawn or revised and the person is notified by the board thereof.",
    "(f) If under this section an amount that was withheld and not remitted to the board is final and due and payable by the employer, and credited to the person’s account, this remedy shall be the exclusive remedy for the person to recover that amount from the employer.",
    "(g) This section shall apply to determinations made by the board on or after the effective date of the act adding this section."]
  -- CA:46452@RTC46452.19913006
  | .ca46452 =>
    ["(a) If the purchaser of a business or stock of goods fails to withhold from the purchase price as required, he or she shall become personally liable for the payment of the amount required to be withheld by him or her to the extent of the purchase price valued in money.",
    "(b) (1) Within 60 days after the latest of the dates specified in paragraph (2), the board shall either issue the certificate or mail notice to the purchaser at his or her address as it appears on the records of the board of the amount that is required to be paid as a condition of issuing the certificate.",
    "(2) For purposes of paragraph (1), the latest of the following dates shall apply:",
    "(A) The date the board receives a written request from the purchaser for a certificate.",
    "(B) The date of the sale of the business or stock of goods.",
    "(C) The date the former owner’s records are made available for audit.",
    "(c) Failure of the board to mail the notice referred to in subdivision (b) shall release the purchaser from any further obligation to withhold from the purchase price under this article. The last date upon which the obligation of the successor may be enforced shall be not later than three years after the date the board is notified of the purchase of the business or stock of goods."]
  -- CA:60472@RTC60472.19977613
  | .ca60472 =>
    ["(a) If the purchaser of a business or stock of goods fails to withhold the purchase price as required, he or she becomes personally liable for the payment of the amount required to be withheld by him or her to the extent of the purchase price valued in money.",
    "(b) (1) Within 60 days after the latest of the dates specified in paragraph (2), the board shall either issue the certificate or mail notice to the purchaser at his or her address as it appears on the records of the board of the amount that is required to be paid as a condition of issuing the certificate.",
    "(2) For purposes of paragraph (1), the latest of the following dates shall apply:",
    "(A) The date the board receives a written request from the purchaser for a certificate.",
    "(B) The date the former owner’s records are made available for audit.",
    "(c) Failure of the board to mail the notice referred to in subdivision (b) shall release the purchaser from any further obligation to withhold from the purchase price under this article. The last day upon which the obligation of the successor may be enforced shall be no later than three years after the date the board is notified of the purchase of the business or stock of goods."]
  -- CA:6812@RTC6812.19912367
  | .ca6812 =>
    ["(a) If the purchaser of a business or stock of goods fails to withhold from the purchase price as required, he or she becomes personally liable for the payment of the amount required to be withheld by him or her to the extent of the purchase price, valued in money.",
    "(b) (1) Within 60 days after the latest of the dates specified in paragraph (2), the board shall either issue the certificate or mail notice, to the purchaser at his or her address as it appears on the records of the board, of the amount that must be paid as a condition of issuing the certificate.",
    "(2) For purposes of paragraph (1), the latest of the following dates shall apply:",
    "(A) The date the board receives a written request from the purchaser for a certificate.",
    "(B) The date of the sale of the business or stock of goods.",
    "(C) The date the former owner’s records are made available for audit.",
    "(c) Failure of the board to mail the notice referred to in subdivision (b) will release the purchaser from any further obligation to withhold from the purchase price as above provided. The last date upon which the obligation of the successor may be enforced shall be not later than three years after the date the board is notified of the purchase of the business or stock of goods."]
  -- CA:9022@RTC9022.199123613
  | .ca9022 =>
    ["(a) If the purchaser of a business or stock of goods fails to withhold the purchase price as required, he or she becomes personally liable for the payment of the amount required to be withheld by him or her to the extent of the purchase price valued in money.",
    "(b) (1) Within 60 days after the latest of the dates specified in paragraph (2), the board shall either issue the certificate or mail notice to the purchaser at his or her address as it appears on the records of the board of the amount that must be paid as a condition of issuing the certificate.",
    "(2) For purposes of paragraph (1), the latest of the following dates shall apply:",
    "(A) The date the board receives a written request from the purchaser for a certificate.",
    "(B) The date of the sale of the business or stock of goods.",
    "(C) The date the former owner’s records are made available for audit.",
    "(c) Failure of the board to mail the notice referred to in subdivision (b) shall release the purchaser from any further obligation to withhold from the purchase price under this article. The last date upon which the obligation of the successor may be enforced shall be not later than three years after the date the board is notified of the purchase of the business or stock of goods."]
  -- CA:13108@RTC13108.201333130
  | .ca13108 =>
    ["(a) A judgment shall not be rendered in favor of the plaintiff when the action is brought by or in the name of an assignee of the insurer paying the tax, interest, or penalties, or by any person other than the insurer that has paid the tax, interest, or penalties.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:43478@RTC43478.198249640
  | .ca43478 =>
    ["A judgment shall not be rendered in favor of the plaintiff in any action brought against the board to recover any tax paid when the action is brought by or in the name of an assignee of the taxpayer paying the tax or by any person other than the person who has paid the tax.",
    "As used in this section, “assignee” does not include a person who has acquired the business of the taxpayer which gave rise to the taxes and who is thereby a successor in interest to the taxpayer."]
  -- CA:45708@RTC45708.198713196
  | .ca45708 =>
    ["A judgment shall not be rendered in favor of the plaintiff in any action brought against the board to recover any fee paid when the action is brought by or in the name of an assignee of the fee payer paying the tax or by any person other than the person who has paid the fee.",
    "As used in this section, “assignee” does not include a person who has acquired the business of the fee payer which gave rise to the fees and who is thereby a successor in interest to the fee payer."]
  -- CA:46528@RTC46528.19913006
  | .ca46528 =>
    ["A judgment shall not be rendered in favor of the plaintiff in any action brought against the board to recover any fee paid when the action is brought by or in the name of an assignee of the feepayer paying the fee or by any person other than the person who has paid the fee.",
    "As used in this section, “assignee” does not include a person who has acquired the business of the feepayer which gave rise to the fees and who is thereby a successor in interest to the feepayer."]
  -- CA:50149@RTC50149.198914426
  | .ca50149 =>
    ["(a) A judgment made pursuant to Section 50145 shall not be rendered in favor of the plaintiff in any action brought against the board to recover any fee paid when the action is brought by or in the name of an assignee of the fee payer paying the tax or by any person other than the person who has paid the fee.",
    "(b) For purposes of this section, “assignee” does not include a person who has acquired the business of the fee payer which gave rise to the fees and who is thereby a successor in interest to the fee payer."]
  -- CA:55248@RTC55248.19924071
  | .ca55248 =>
    ["A judgment shall not be rendered in favor of the plaintiff in any action brought against the board to recover any fee paid when the action is brought by or in the name of an assignee of the feepayer paying the fee or by any person other than the person who has paid the fee.",
    "As used in this section, “assignee” does not include a person who has acquired the business of the feepayer which gave rise to the fee and who is thereby a successor in interest to the feepayer."]
  -- CA:7076@RTC7076.2003871
  | .ca7076v2003871 =>
    ["(a) The State Board of Equalization shall determine which taxpayer’s accounts are eligible for the managed audit program in a manner that is consistent with the efficient use of its auditing resources and the maximum effectiveness of the program.",
    "(b) A taxpayer is not required to participate in the managed audit program."]
  -- CA:7076.1@RTC7076.1.2003871
  | .ca7076x1 =>
    ["A taxpayer’s account is eligible for the managed audit program only if the taxpayer meets all of the following criteria:",
    "(a) The taxpayer’s business involves few or no statutory exemptions.",
    "(b) The taxpayer’s business involves a single or small number of clearly defined taxability issues.",
    "(c) The taxpayer is taxed pursuant to this part and agrees to participate in the managed audit program.",
    "(d) The taxpayer has the resources to comply with the managed audit instructions provided by the board."]
  -- CA:7076.2@RTC7076.2.2003871
  | .ca7076x2 =>
    ["(a) If the board selects a taxpayer’s account for a managed audit, all of the following apply:",
    "(1) The board shall identify all of the following:",
    "(A) The audit period covered by the managed audit.",
    "(B) The types of transactions covered by the managed audit.",
    "(C) The specific procedures that the taxpayer is to follow in determining any liability.",
    "(D) The records to be reviewed by the taxpayer.",
    "(E) The manner in which the types of transactions are to be scheduled for review.",
    "(F) The time period for completion of the managed audit.",
    "(G) The time period for the payment of the liability and interest.",
    "(H) Any other criteria that the board may require for completion of the managed audit.",
    "(2) The taxpayer shall:",
    "(A) Examine its books, records, and equipment to determine if it has any unreported tax liability for the audit period.",
    "(B) Make available to the board for verification all computations, books, records, and equipment examined pursuant to subparagraph (A).",
    "(b) The information provided by the taxpayer pursuant to paragraph (2) of subdivision (a) is the same information that is required for the completion of any other audit that the board may conduct."]
  -- CA:7076.3@RTC7076.3.2003871
  | .ca7076x3 =>
    ["Nothing in this article limits the board’s authority to examine the books, papers, records, and equipment of a taxpayer under Section 7054."]
  -- CA:7076.4@RTC7076.4.2003871
  | .ca7076x4 =>
    ["Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period. Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the taxpayer in a manner to be determined by the board under law."]
  -- CA:40177@RTC40177.201410521
  | .ca40177 =>
    ["(a) The board shall determine which electric utility’s accounts are eligible for the managed audit program in a manner that is consistent with the efficient use of its auditing resources and the maximum effectiveness of the program.",
    "(b) An electric utility is not required to participate in the managed audit program."]
  -- CA:40177.1@RTC40177.1.201410522
  | .ca40177x1 =>
    ["An electric utility’s account is eligible for the managed audit program only if the electric utility meets all of the following criteria:",
    "(a) The electric utility’s business involves few or no statutory exemptions.",
    "(b) The electric utility’s business involves a single or small number of clearly defined taxability issues.",
    "(c) The electric utility is subject to this part and agrees to participate in the managed audit program.",
    "(d) The electric utility has the resources to comply with the managed audit instructions provided by the board."]
  -- CA:40177.2@RTC40177.2.201410523
  | .ca40177x2 =>
    ["(a) If the board selects an electric utility’s account for a managed audit, all of the following apply:",
    "(1) The board shall identify all of the following:",
    "(A) The audit period covered by the managed audit.",
    "(B) The types of transactions covered by the managed audit.",
    "(C) The specific procedures that the electric utility is to follow in determining any liability.",
    "(D) The records to be reviewed by the electric utility.",
    "(E) The manner in which the types of transactions are to be scheduled for review.",
    "(F) The time period for completion of the managed audit.",
    "(G) The time period for the payment of the liability and interest.",
    "(H) Any other criteria that the board may require for completion of the managed audit.",
    "(2) The electric utility shall:",
    "(A) Examine its records, meters, and equipment to determine if it has any unreported tax liability for the audit period.",
    "(B) Make available to the board for verification all computations and records, meters, and equipment examined pursuant to subparagraph (A).",
    "(b) The information provided by the electric utility pursuant to paragraph (2) of subdivision (a) is the same information that is required for the completion of any other audit that the board may conduct."]
  -- CA:19722@RTC19722.20103592
  | .ca19722 =>
    ["(a) (1) Restitution orders or any other amounts imposed by a court of competent jurisdiction for criminal offenses upon a person or any other entity that are due and payable to the Franchise Tax Board may be collected by the Franchise Tax Board in any manner provided by law for collection of a delinquent income tax liability, including, but not limited to, issuance of an order and levy under Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure in the manner provided for earnings withholding orders for taxes.",
    "(2) Amounts imposed by a court of competent jurisdiction as an order of restitution for criminal offenses shall be treated as final and due and payable to the State of California on the date that amount is established on the records of the Franchise Tax Board.",
    "(b) Part 10 (commencing with Section 17001), this part, Part 10.7 (commencing with Section 21001), and Part 11 (commencing with Section 23001) shall apply to amounts collected under this section in the same manner and with the same force and effect and to the full extent as if the language of those laws had been incorporated in full into this section, except to the extent that any provision is either inconsistent with this section or is not relevant to this section.",
    "(c) Notwithstanding Chapter 6 (commencing with Section 19301), no refund or credit may be allowed for any amounts paid or payments applied under this section.",
    "(d) Amounts authorized to be collected pursuant to this section shall accrue interest at the greater of the rate applicable to the amounts being collected or the rate provided under Section 19521 from and after the date the amounts are established on the records of the Franchise Tax Board.",
    "(e) Amounts authorized to be collected pursuant to this section are not subject to Section 19255.",
    "(f) Notwithstanding Section 19204 or Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code, any portion of the amounts authorized to be collected under this section that remain unsatisfied may be collected by the recording of a Notice of State Tax Lien. The Franchise Tax Board may record or extend a recorded Notice of State Tax Lien at any time until the amount due, including any accrued interest, is paid in full.",
    "(g) The Franchise Tax Board may retain those amounts ordered to be paid by a court of competent jurisdiction by a person or any other entity for the costs of investigation incurred by the Franchise Tax Board.",
    "(h) This section shall apply on and after January 1, 2011, to amounts authorized to be collected pursuant to this section that are due and payable to the Franchise Tax Board before, on, or after January 1, 2011."]
  -- CA:30483@RTC30483.201172719
  | .ca30483 =>
    ["(a) (1) Restitution orders or any other amounts imposed by a court of competent jurisdiction for criminal offenses upon a person or any other entity that are due and payable to the board may be collected by the board in any manner provided by law for collection of a delinquent cigarette and tobacco products tax liability, including, but not limited to, issuance of an order and levy under Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure in the manner provided for earnings withholding orders for taxes.",
    "(2) Amounts imposed by a court of competent jurisdiction as an order of restitution for criminal offenses shall be treated as final and due and payable to the State of California on the date that amount is established on the records of the board.",
    "(b) This part shall apply to amounts collected under this section in the same manner and with the same force and effect and to the full extent as if the language of those laws had been incorporated in full into this section, except to the extent that any provision is either inconsistent with this section or is not relevant to this section.",
    "(c) Notwithstanding Chapter 6 (commencing with Section 30361), a refund or credit shall not be allowed for any amounts paid or payments applied under this section.",
    "(d) Amounts authorized to be collected pursuant to this section may accrue interest at the greater of the rate applicable to the amounts being collected or the rate provided under Section 6591.5 from and after the date the amounts are established on the records of the board.",
    "(e) Amounts authorized to be collected pursuant to this section shall not be subject to any statute of limitations set forth in Chapter 5 (commencing with Section 30301).",
    "(f) Notwithstanding Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code, any portion of the amounts authorized to be collected under this section that remain unsatisfied may be collected by the recording of a notice of state tax lien. The board may record or extend a recorded notice of state tax lien at any time until the amount due, including any accrued interest, is paid in full.",
    "(g) This section shall apply on and after January 1, 2012, to amounts authorized to be collected pursuant to this section that are due and payable to the board before, on, or after January 1, 2012."]
  -- CA:60709@RTC60709.201172720
  | .ca60709 =>
    ["(a) (1) Restitution orders or any other amounts imposed by a court of competent jurisdiction for criminal offenses upon a person or any other entity that are due and payable to the board may be collected by the board in any manner provided by law for collection of a delinquent diesel fuel tax liability, including, but not limited to, issuance of an order and levy under Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure in the manner provided for earnings withholding orders for taxes.",
    "(2) Amounts imposed by a court of competent jurisdiction as an order of restitution for criminal offenses shall be treated as final and due and payable to the State of California on the date that amount is established on the records of the board.",
    "(b) Part 31 (commencing with Section 60001) shall apply to amounts collected under this section in the same manner and with the same force and effect and to the full extent as if the language of those laws had been incorporated in full into this section, except to the extent that any provision is either inconsistent with this section or is not relevant to this section.",
    "(c) Notwithstanding Chapter 8 (commencing with Section 60501), a refund or credit shall not be allowed for any amounts paid or payments applied under this section.",
    "(d) Amounts authorized to be collected pursuant to this section may accrue interest at the greater of the rate applicable to the amounts being collected or the rate provided under Section 6591.5 from and after the date the amounts are established on the records of the board.",
    "(e) Amounts authorized to be collected pursuant to this section are not subject to any statute of limitations set forth in Chapter 7 (commencing with Section 60401).",
    "(f) Notwithstanding Sections 60441 to 60445, inclusive, or Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code, any portion of the amounts authorized to be collected under this section that remain unsatisfied may be collected by the recording of a notice of state tax lien. The board may record or extend a recorded notice of state tax lien at any time until the amount due, including any accrued interest, is paid in full.",
    "(g) This section shall apply on and after January 1, 2012, to amounts authorized to be collected pursuant to this section that are due and payable to the board before, on, or after January 1, 2012."]
  -- CA:7157@RTC7157.201172712
  | .ca7157 =>
    ["(a) (1) Restitution orders or any other amounts imposed by a court of competent jurisdiction for criminal offenses upon a person or any other entity that are due and payable to the board may be collected by the board in any manner provided by law for collection of a delinquent sales and use tax liability, including, but not limited to, issuance of an order and levy under Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure in the manner provided for earnings withholding orders for taxes.",
    "(2) Amounts imposed by a court of competent jurisdiction as an order of restitution for criminal offenses shall be treated as final and due and payable to the State of California on the date that amount is established on the records of the board.",
    "(b) Part 1 (commencing with Section 6001), Part 1.5 (commencing with Section 7200), Part 1.6 (commencing with Section 7251), and Part 1.7 (commencing with Section 7285) shall apply to amounts collected under this section in the same manner and with the same force and effect and to the full extent as if the language of those laws had been incorporated in full into this section, except to the extent that any provision is either inconsistent with this section or is not relevant to this section.",
    "(c) Notwithstanding Chapter 7 (commencing with Section 6901), a refund or credit shall not be allowed for any amounts paid or payments applied under this section.",
    "(d) Amounts authorized to be collected pursuant to this section may accrue interest at the greater of the rate applicable to the amounts being collected or the rate provided under Section 6591.5 from and after the date the amounts are established on the records of the board.",
    "(e) Amounts authorized to be collected pursuant to this section shall not be subject to any statute of limitations set forth in Chapter 6 (commencing with Section 6701).",
    "(f) Notwithstanding Section 6738 or Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code, any portion of the amounts authorized to be collected under this section that remain unsatisfied may be collected by the recording of a notice of state tax lien. The board may record or extend a recorded notice of state tax lien at any time until the amount due, including any accrued interest, is paid in full.",
    "(g) This section shall apply on and after January 1, 2012, to amounts authorized to be collected pursuant to this section that are due and payable to the board before, on, or after January 1, 2012."]
  -- CA:8407@RTC8407.201172714
  | .ca8407 =>
    ["(a) (1) Restitution orders or any other amounts imposed by a court of competent jurisdiction for criminal offenses upon a person or any other entity that are due to the State of California and payable to the Controller may be collected by the Controller in any manner provided by law for collection of a delinquent motor vehicle fuel tax liability, including, but not limited to, issuance of an order and levy under Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure in the manner provided for earnings withholding orders for taxes.",
    "(2) Amounts imposed by a court of competent jurisdiction as an order of restitution for criminal offenses shall be treated as final and due and payable to the State of California on the date that amount is established on the records of the board.",
    "(b) This part shall apply to amounts collected under this section in the same manner and with the same force and effect and to the full extent as if the language of those laws had been incorporated in full into this section, except to the extent that any provision is either inconsistent with this section or is not relevant to this section.",
    "(c) Notwithstanding Chapter 7 (commencing with Section 8101), no refund or credit may be allowed for any amounts paid or payments applied under this section.",
    "(d) Amounts authorized to be collected pursuant to this section may accrue interest at the greater of the rate applicable to the amounts being collected or the rate provided under Section 6591.5 from and after the date the amounts are established on the records of the board.",
    "(e) Amounts authorized to be collected pursuant to this section are not subject to any statute of limitations set forth in Chapter 6 (commencing with Section 7851).",
    "(f) Notwithstanding Section 7872 or Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code, any portion of the amounts authorized to be collected under this section that remain unsatisfied may be collected by the recording of a notice of state tax lien. The Controller may record or extend a recorded notice of state tax lien at any time until the amount due, including any accrued interest, is paid in full.",
    "(g) This section shall apply on and after January 1, 2012, to amounts authorized to be collected pursuant to this section that are due to the State of California and payable to the Controller before, on, or after January 1, 2012."]
  -- CA:19717@RTC19717.199993133
  | .ca19717 =>
    ["(a) The prevailing party may be awarded a judgment for reasonable litigation costs incurred, in the case of any civil proceeding brought by or against the State of California in a court of record of this state in connection with the determination, collection, or refund of any tax, interest, or penalty under this part.",
    "(b) (1) A judgment for reasonable litigation costs shall not be awarded under subdivision (a) unless the court determines that the prevailing party has exhausted all administrative remedies available to that party under this part, including the filing of an appeal as provided in Section 19324. Any failure to agree to an extension of the time for the assessment of any tax shall not be taken into account for purposes of determining whether the prevailing party meets the requirements of the preceding sentence.",
    "(2) An award under subdivision (a) shall be made only for reasonable litigation costs which are allocable to the State of California and not to any other party to the action or proceeding.",
    "(3) No award for reasonable litigation costs may be made under subdivision (a) with respect to any portion of the civil proceeding during which the prevailing party has unreasonably protracted that proceeding.",
    "(c) For purposes of this section:",
    "(1) “Reasonable litigation costs” includes any of the following:",
    "(A) Reasonable court costs.",
    "(B) Based upon prevailing market rates for the kind or quality of services furnished, any of the following:",
    "(i) The reasonable expenses of expert witnesses in connection with the civil proceeding, except that no expert witness shall be compensated at a rate in excess of the highest rate of compensation for expert witnesses paid by the State of California.",
    "(ii) The reasonable cost of any study, analysis, engineering report, test, or project which is found by the court to be necessary for the preparation of the party’s case.",
    "(iii) Reasonable fees paid or incurred for the services of attorneys in connection with the civil proceeding, except that those fees shall not be in excess of one hundred twenty-five dollars ($125) per hour unless the court determines that a special factor, such as the limited availability of qualified attorneys for the proceeding, the difficulty of the issues presented in the case, or the local availability of tax expertise justifies a higher rate. In the case of each calendar year beginning with calendar year 2001, the Franchise Tax Board shall recompute the dollar amount referred to in the preceding sentence. That computation shall be made by increasing the amount in this clause by an amount equal to the cost-of-living adjustment determined under subdivision (h) of Section 17041. If any resulting dollar amount is not a multiple of ten dollars ($10), that dollar amount shall be rounded to the nearest multiple of ten dollars ($10).",
    "(iv) The court may award reasonable attorney fees under subdivision (a) in excess of the attorney fees paid or incurred if the fees are less than the reasonable attorneys’ fees because the attorney is representing the prevailing party for no fee or for a fee which (taking into account all the facts and circumstances) is no more than a nominal fee. This clause shall apply only if the award is paid to the attorney or the attorney’s employer.",
    "(2) (A) “Prevailing party” means any party to any proceeding described in subdivision (a) (other than the State of California or any creditor of the taxpayer involved) that meets either of the following criteria:",
    "(i) Has substantially prevailed with respect to the amount in controversy.",
    "(ii) Has substantially prevailed with respect to the most significant issue or set of issues presented.",
    "(B) (i) A party shall not be treated as the prevailing party in a proceeding to which subdivision (a) applies if the State of California establishes that its position in the proceeding was substantially justified.",
    "(ii) For purposes of clause (i), the position of the State of California shall be presumed not to be substantially justified if the Franchise Tax Board did not follow its applicable published guidance in the administrative proceeding. This presumption may be rebutted.",
    "(iii) For purposes of clause (ii), the term “applicable published guidance” means either of the following:",
    "(I) A regulation, legal ruling, notice, information release, or announcement.",
    "(II) Any chief counsel ruling or determination letter issued to the taxpayer.",
    "(iv) For purposes of clause (i), in determining whether the position of the Franchise Tax Board was substantially justified, the court shall take into account whether the Franchise Tax Board has lost in any California Court of Appeal in another district on substantially similar issues, as reflected in a decision certified for publication.",
    "(C) Any determination under this paragraph as to whether a party is a prevailing party shall be made by either of the following:",
    "(i) The court.",
    "(ii) An agreement of the parties.",
    "(3) The term “civil proceeding” includes a civil action.",
    "(d) For purposes of this section, in the case of multiple actions which could have been joined or consolidated, or a case or cases involving a return or returns of the same taxpayer (including joint returns of married individuals) which could have been joined in a single proceeding in the same court, the actions or cases shall be treated as one civil proceeding regardless of whether the joinder or consolidation actually occurs, unless the court in which the action is brought determines, in its discretion, that it would be inappropriate to treat the actions or cases as joined or consolidated for purposes of this section.",
    "(e) An order granting or denying an award for reasonable litigation costs under subdivision (a), in whole or in part, shall be incorporated as a part of the decision or judgment in the case and shall be subject to appeal in the same manner as the decision or judgment.",
    "(f) For purposes of this section, “position of the State of California” includes either of the following:",
    "(1) The position taken by the State of California in the civil proceeding.",
    "(2) Any administrative action or inaction by the Franchise Tax Board (and all subsequent administrative action or inaction) upon which that proceeding is based.",
    "(g) The amendments made by the act amending this subdivision are effective for costs incurred and services performed more than 180 days after the effective date of the act amending this subdivision."]
  -- CA:7156@RTC7156.198815742
  | .ca7156 =>
    ["(a) In the case of any civil proceeding which is—",
    "(1) Brought by or against the State of California in connection with the determination, collection, or refund of any tax, interest, or penalty under this part, and",
    "(2) Brought in a court of record of this state,",
    "the prevailing party may be awarded a judgment for reasonable litigation costs incurred in that proceeding.",
    "(b) (1) A judgment for reasonable litigation costs shall not be awarded under subdivision (a) unless the court determines that the prevailing party has exhausted the administrative remedies available to that party under this part.",
    "(2) An award under subdivision (a) shall be made only for reasonable litigation costs which are allocable to the State of California and not to any other party to the action or proceeding.",
    "(3) No award for reasonable litigation costs may be made under subdivision (a) with respect to any declaratory judgment proceeding.",
    "(4) No award for reasonable litigation costs may be made under subdivision (a) with respect to any portion of the civil proceeding during which the prevailing party has unreasonably protracted that proceeding.",
    "(c) For purposes of this section—",
    "(1) The term “reasonable litigation costs” includes any of the following:",
    "(A) Reasonable court costs.",
    "(B) Based upon prevailing market rates for the kind or quality of services furnished any of the following:",
    "(i) The reasonable expenses of expert witnesses in connection with the civil proceeding, except that no expert witness shall be compensated at a rate in excess of the highest rate of compensation for expert witnesses paid by the State of California.",
    "(ii) The reasonable cost of any study, analysis, engineering report, test, or project which is found by the court to be necessary for the preparation of the party’s case.",
    "(iii) Reasonable fees paid or incurred for the services of attorneys in connection with the civil proceeding, except that those fees shall not be in excess of seventy-five dollars ($75) per hour unless the court determines that an increase in the cost of living or a special factor, such as the limited availability of qualified attorneys for the proceeding, justifies a higher rate.",
    "(2) (A) The term “prevailing party” means any party to any proceeding described in subdivision (a) (other than the State of California or any creditor of the taxpayer involved) which—",
    "(i) Establishes that the position of the State of California in the civil proceeding was not substantially justified, and",
    "(ii) (I) Has substantially prevailed with respect to the amount in controversy, or",
    "(II) Has substantially prevailed with respect to the most significant issue or set of issues presented.",
    "(B) Any determination under subparagraph (A) as to whether a party is a prevailing party shall be made—",
    "(i) By the court, or",
    "(ii) By agreement of the parties.",
    "(3) The term “civil proceeding” includes a civil action.",
    "(d) For purposes of this section, in the case of—",
    "(1) Multiple actions which could have been joined or consolidated, or",
    "(2) A case or cases involving a return or returns of the same taxpayer which could have been joined in a single proceeding in the same court,",
    "these actions or cases shall be treated as one civil proceeding regardless of whether the joinder or consolidation actually occurs, unless the court in which the action is brought determines, in its discretion, that it would be inappropriate to treat these actions or cases as joined or consolidated for purposes of this section.",
    "(e) An order granting or denying an award for reasonable litigation costs under subdivision (a), in whole or in part, shall be incorporated as a part of the decision or judgment in the case and shall be subject to appeal in the same manner as the decision or judgment.",
    "(f) For purposes of this section, “position of the State of California” includes either of the following:",
    "(1) The position taken by the State of California in the civil proceeding.",
    "(2) Any administrative action or inaction by the State Board of Equalization (and all subsequent administrative action or inaction) upon which that proceeding is based."]
  -- CA:50162@RTC50162.199762019
  | .ca50162 =>
    ["(a) Upon request from the officials to whom is entrusted the enforcement of the motor fuel tax laws of another government, the board may furnish to those officials any information in the possession of the board that is deemed essential to the enforcement of the motor fuel tax laws. Any information so furnished shall not be used for any purpose other than that for which it was furnished.",
    "(b) The board may furnish to any state or federal agency investigating violations of or enforcing any state or federal law related to motor fuels any motor fuel information in the possession of the board that is deemed necessary for the enforcement of those laws."]
  -- CA:60608@RTC60608.199860960
  | .ca60608 =>
    ["(a) Upon request from the officials to whom is entrusted the enforcement of the motor fuel tax laws of another government, the board may furnish to those officials the information in the possession of the board that is deemed essential to the enforcement of the motor fuel tax laws.",
    "Any information so furnished shall not be used for any purpose other than that for which it was furnished.",
    "(b) The board may furnish to any state or federal agency investigating violations of or enforcing any state or federal law related to motor fuels any motor fuel information in the possession of the board that is deemed necessary for the enforcement of those laws.",
    "(c) The board may furnish any interstate user information obtained by the board under this part to any state or federal agency for use by that agency in the enforcement of interstate user registration or licensing laws, or interstate vehicle registration or licensing laws."]
  -- CA:8255@RTC8255.19976204.5
  | .ca8255 =>
    ["(a) Upon request from the officials to whom is entrusted the enforcement of the motor fuel tax law of another government the board or the Controller may furnish to such officials such information in the possession of the board or the Controller which is deemed essential to the enforcement of the motor fuel tax laws.",
    "Any information so furnished shall not be used for any purpose other than that for which it was furnished.",
    "(b) The board may furnish to any state or federal agency investigating violations of or enforcing any state or federal law related to motor fuels any motor fuel information in the possession of the board that is deemed necessary for the enforcement of those laws."]
  -- CA:9255.1@RTC9255.1.199860922
  | .ca9255x1 =>
    ["(a) Upon request from the officials to whom is entrusted the enforcement of the motor fuel tax laws of another government, the board may furnish to those officials any information in the possession of the board that is deemed essential to the enforcement of the motor fuel tax laws. Any information so furnished shall not be used for any purpose other than that for which it was furnished.",
    "(b) The board may furnish to any state or federal agency investigating violations of or enforcing any state or federal law related to motor fuels any motor fuel information in the possession of the board that is deemed necessary for the enforcement of those laws.",
    "(c) The board may furnish any interstate user information obtained by the board under this part to any state or federal agency for use by that agency in the enforcement of interstate user registration or licensing laws, or interstate vehicle registration or licensing laws."]
  -- CA:30455@RTC30455.199762010
  | .ca30455 =>
    ["It is unlawful for the board or any person having an administrative duty under this part to make known in any manner whatever the business affairs, operations, or information obtained by an investigation of records and equipment of any person visited or examined in the discharge of official duty, or the amount or source of income, profits, losses, expenditures, or any particular thereof, set forth or disclosed in any report, or to permit any report or copy thereof or any book containing any abstract or particulars thereof to be seen or examined by any person. However, the Governor may, by general or special order, authorize examination of the records maintained by the board under this part by other state officers, by tax officers of another state, by the federal government, if a reciprocal arrangement exists, or by any other person.",
    "Successors, receivers, trustees, executors, administrators, assignees, and guarantors, if directly interested, may be given information as to the items included in the measure and amounts of any unpaid tax or amounts of tax required to be collected, interest, and penalties.",
    "Nothing in this section shall prevent the board from exchanging with officials of other states information concerning interstate shipments of cigarettes or tobacco products.",
    "Any violation of this section is a misdemeanor and is punishable by a fine not exceeding one thousand dollars ($1,000), by imprisonment not exceeding one year, or by both, in the discretion of the court."]
  -- CA:43651@RTC43651.2021432155
  | .ca43651 =>
    ["(a) The California Department of Tax and Fee Administration shall provide to the State Department of Public Health or the Department of Toxic Substances Control any and all information obtained under this part relating to the fee collected for that agency.",
    "(b) The Department of Toxic Substances Control and the California Department of Tax and Fee Administration may utilize any information obtained pursuant to this part to develop data on the generation or disposal of hazardous or extremely hazardous waste within the state. Notwithstanding any other provision of this section, the Department of Toxic Substances Control may make waste generation and disposal data available to the public.",
    "(c) It shall be unlawful for the California Department of Tax and Fee Administration, the State Department of Public Health, the Department of Toxic Substances Control, or any person having an administrative duty under this part to make known, in any manner whatever, the name, business affairs, operations, or any other information pertaining to a taxpayer or to permit any return or report, or copy thereof, or any fee billing or book containing any abstract or particulars thereof, to be seen or examined by any person not expressly authorized by subdivision (a) and this subdivision. However, the Governor may, by general or special order, authorize examination of the records maintained by the California Department of Tax and Fee Administration under this part by other state officers, by tax officers of another state, by the federal government, if a reciprocal arrangement exists, or by any other person. The information so obtained pursuant to the order of the Governor shall not be made public except to the extent and in the manner that the order may authorize that it be made public.",
    "(d) Notwithstanding subdivision (c), the successors, receivers, trustees, executors, administrators, assignees, and guarantors, if directly interested, may be given information regarding the determination of any unpaid tax or the amount of taxes, interest, or penalties required to be collected or assessed.",
    "(e) Nothing in this section shall be construed as limiting or increasing the public’s access to information on any aspect of hazardous or extremely hazardous waste generation or disposal collected pursuant to other state or local laws, regulations, or ordinances.",
    "(f) Notwithstanding subdivision (c), a feepayer may be given otherwise confidential information, subject to the limitations provided in the Information Practices Act of 1977 (Chapter 1 (commencing with Section 1798) of Title 1.8 of Part 4 of Division 3 of the Civil Code), about another feepayer to the extent the information is necessary to establish that the feepayer is responsible for paying the Childhood Lead Poisoning Prevention Fee imposed pursuant to Chapter 5 (commencing with Section 105275) of Division 103 of the Health and Safety Code due to their historical association with that feepayer."]
  -- CA:46751@RTC46751.202111596
  | .ca46751 =>
    ["(a) The California Department of Tax and Fee Administration shall provide any and all information obtained under this part to the administrator.",
    "(b) The administrator and the California Department of Tax and Fee Administration may use any information obtained pursuant to this part to develop data on oil spill prevention, abatement, and cleanup within the state. Notwithstanding any other provision of this section, the administrator may make oil and renewable fuel spill prevention, abatement, and cleanup public.",
    "(c) It shall be unlawful for the California Department of Tax and Fee Administration or any person having an administrative duty under Chapter 7.4 (commencing with Section 8670.1) of Division 1 of Title 2 of the Government Code or Division 7.8 (commencing with Section 8750) of the Public Resources Code to make known, in any manner whatever, the business affairs, operations, or any other information pertaining to a fee payer that was submitted to the California Department of Tax and Fee Administration in a report or return required by this part, or to permit any report or copy thereof or any book containing any abstract or particulars thereof to be seen or examined by any person not expressly authorized by subdivision (a), subdivision (d), and this subdivision. However, the Governor may, by general or special order, authorize examination of the records maintained by the California Department of Tax and Fee Administration under this part by other state officers, by officers of another state, by the federal government, if a reciprocal arrangement exists, or by any other person. The information so obtained pursuant to the order of the Governor shall not be made public except to the extent and in the manner that the order may authorize that it be made public.",
    "(d) The California Department of Tax and Fee Administration may furnish to any state or federal agency investigating violations of or enforcing any state or federal law related to crude oil, petroleum products, and renewable fuel any crude oil, petroleum products, and renewable fuel information in the possession of the California Department of Tax and Fee Administration that is deemed necessary for the enforcement of those laws.",
    "(e) Notwithstanding subdivision (c), the successors, receivers, trustees, executors, administrators, assignees, and guarantors, if directly interested, may be given information regarding the determination of any unpaid fee or the amount of fees, interest, or penalties required to be collected or assessed.",
    "(f) Nothing in this section shall be construed as limiting or increasing the public’s access to information on any aspect of oil spill prevention, abatement, and cleanup collected pursuant to other state or local laws, regulations, or ordinances."]
  -- CA:55381@RTC55381.202351138
  | .ca55381 =>
    ["(a) If the department collects a fee pursuant to this part on behalf of a state agency or pursuant to an interagency agreement with a state agency, or if the fee collected pursuant to this part is used to fund a program administered by a state agency, the department shall provide that state agency with any and all information obtained under this part relating to that fee.",
    "(b) It shall be unlawful for the department, the state agency for which the department collects the fee, or any person having an administrative duty under this part to make known, in any manner whatsoever, the business affairs, operations, or any other information pertaining to a feepayer that was submitted to the department in a report or return required by this part, or to permit any report or copy thereof to be seen or examined by any person not expressly authorized by subdivision (a) and this subdivision. However, the Governor may, by general or special order, authorize examination of the records maintained by the department under this part by other state officers, by officers of another state, by the federal government, if a reciprocal arrangement exists, or by any other person. The information so obtained pursuant to the order of the Governor shall not be made public except to the extent and in the manner that the order may authorize that it be made public.",
    "(c) Notwithstanding subdivision (b), the predecessors, successors, receivers, trustees, executors, administrators, assignees, and guarantors of a feepayer, if directly interested, may be given information regarding the determination of any unpaid fees or the amount of the fees, interest, or penalties required to be collected or assessed.",
    "(d) Notwithstanding subdivision (b), information regarding the determination of any unpaid fees or the amount of the fees, interest, or penalties required to be collected or assessed may be disclosed to any agent of a vessel owner or operator subject to the fees imposed by Chapter 4 (commencing with Section 71215) of Division 36 of the Public Resources Code."]
  -- CA:9255@RTC9255.19976206
  | .ca9255 =>
    ["It is unlawful for the board or any person having an administrative duty under this part to make known in any manner whatever the business affairs, operations, or information obtained by an investigation of records and equipment of any user visited or examined in the discharge of official duty, or the amount or source of income, profits, losses, expenditures, or any particular thereof set forth or disclosed in any return, or to permit any return or copy thereof or any book containing any abstract or particulars thereof to be seen or examined by any person except to another government, state agency or federal agency as specified in Section 9255.1. Information respecting the tax due from a user may be furnished, however, to any person owning or having an interest in a motor vehicle subject to the lien of the tax. The Governor may, by general or special order, authorize examination by other state officers, by tax officers of another state, by the federal government, if a reciprocal arrangement exists, or by any other person of the records maintained by the board under this part. The information so obtained pursuant to the order of the Governor shall not be made public except to the extent and in the manner that the order may authorize that it be made public. Successors, receivers, trustees, executors, administrators, assignees, and guarantors, if directly interested, may be given information as to the items included in the measure and amounts of any unpaid tax or amounts of tax required to be collected, interest and penalties.",
    "Any violation of this section is a misdemeanor and is punishable by a fine not exceeding one thousand dollars ($1,000), by imprisonment not exceeding one year, or by both that fine and imprisonment, in the discretion of the court."]
  -- CA:32455@RTC32455.1965208
  | .ca32455 =>
    ["It is unlawful for the board or any person having an administrative position under this part to make known in any manner whatever any information set forth or disclosed in any report from any winegrower pursuant to this part regarding the names of the purchasers and the amounts of individual sales of wines which the winegrower has exported from this state, or to permit the portion of any report or copy thereof which contains such information to be seen or examined by any person. This section does not prohibit the publication by the board of any winegrower’s total receipts from the export of wines from this state.",
    "Nothing in this section shall prevent the board from exchanging with officials of other states information concerning the interstate shipments of wine."]
  -- CA:50159@RTC50159.199994140
  | .ca50159 =>
    ["(a) The board shall provide any information obtained under this part to the State Water Resources Control Board, including any information regarding underground storage tanks containing petroleum.",
    "(b) The State Water Resources Control Board and the board may utilize any information obtained pursuant to this part to develop data on underground storage tanks containing petroleum within the state. Notwithstanding Section 50161, the State Water Resources Control Board may make this underground storage tank data available to the public.",
    "(c) The board may disclose otherwise confidential information obtained from the lessee or operator of an underground storage tank, or from the person who sold or provided petroleum to the lessee or operator of the underground storage tank, only to the fee payer and only to the extent that this information is necessary for assessment, administration, and verification of the underground storage tank fee."]
  -- CA:19195@RTC19195.2021615418
  | .ca19195 =>
    ["(a) Notwithstanding any other provision of law, including Section 7920.500 and Article 3 (commencing with Section 7928.200) of Chapter 14 of Part 5 of Division 10 of Title 1 of the Government Code, the Franchise Tax Board shall make available as a matter of public record at least twice each calendar year a list of the 500 largest tax delinquencies in excess of one hundred thousand dollars ($100,000) under Part 10 and Part 11 of this division. For purposes of compiling the list, a tax delinquency means the total amount owed by a taxpayer to the State of California for which a notice of state tax lien has been recorded in any county recorder’s office in this state, pursuant to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code.",
    "(b) For purposes of the list, a tax delinquency does not include any of the following and may not be included on the list:",
    "(1) A delinquency for which payment arrangements have been agreed to by both the taxpayer and the Franchise Tax Board and the taxpayer is in compliance with the arrangement.",
    "(2) A delinquency for which the taxpayer has filed for bankruptcy protection pursuant to Title 11 of the United States Code.",
    "(3) A delinquency for which the person or persons liable for the tax have contacted the Franchise Tax Board and for which resolution of the tax delinquency has been accepted by the Franchise Tax Board.",
    "(c) Each list shall, with respect to each delinquency, include all the following:",
    "(1) The name of the person or persons liable for payment of the tax and that person’s or persons’ address.",
    "(2) The amount of tax delinquency as shown on the notice or notices of state tax lien and any applicable interest or penalties, less any amounts paid.",
    "(3) The earliest date that a notice of state tax lien was filed.",
    "(4) The type of tax that is delinquent.",
    "(5) The type, status, and license number of any occupational or professional license held by the person or persons liable for payment of the tax.",
    "(6) The names and titles of the principal officers of the person liable for payment of the tax if that person is a limited liability company or corporation. The Franchise Tax Board shall refer to the limited liability company’s or the corporation’s Statement of Information filed with the Secretary of State or to the limited liability company’s or the corporation’s tax return filed pursuant to this part to determine the principal officers of the limited liability company or corporation. Principal officers appearing on a list solely pursuant to this paragraph shall not be subject to Section 494.5 of the Business and Professions Code, or Section 10295.4 of the Public Contract Code.",
    "(d) Prior to making a tax delinquency a matter of public record as required by this section, the Franchise Tax Board shall provide a preliminary written notice to the person or persons liable for the tax by certified mail, return receipt requested. If within 30 days after issuance of the notice, the person or persons do not remit the amount due or make arrangements with the Franchise Tax Board for payment of the amount due, the tax delinquency shall be included on the list.",
    "(e) The list described in subdivision (a) shall include the following:",
    "(1) The telephone number and address of the Franchise Tax Board office to contact if a person believes placement of the person’s name on the list is in error.",
    "(2) The aggregate number of persons that have appeared on the list who have satisfied their delinquencies in their entirety and the dollar amounts, in the aggregate, that have been paid attributable to those delinquencies.",
    "(f) As promptly as feasible, but no later than five business days from the occurrence of any of the following, the Franchise Tax Board shall remove that taxpayer’s name from the list of tax delinquencies:",
    "(1) Tax delinquencies for which the person liable for the tax has contacted the Franchise Tax Board and resolution of the delinquency has been arranged.",
    "(2) Tax delinquencies for which the Franchise Tax Board has verified that an active bankruptcy proceeding has been initiated.",
    "(3) Tax delinquencies for which the Franchise Tax Board has verified that a bankruptcy proceeding has been completed and there are no assets available with which to pay the delinquent amount or amounts.",
    "(4) Tax delinquencies that the Franchise Tax Board has determined to be uncollectible.",
    "(g) A person whose delinquency appears on the list, and who satisfies that delinquency in whole or in part, may request the Franchise Tax Board to include in its list any payments that person made to satisfy the delinquency. Upon receipt of that request, the Franchise Tax Board shall include those payments on the list as promptly as feasible.",
    "(h) Notwithstanding subdivision (a), a person whose delinquency appeared on the list and whose name has been removed pursuant to paragraph (1) of subdivision (f) shall comply with the terms of the arranged resolution. If the person fails to do so, the Franchise Tax Board may add that person’s name to the list of delinquencies without providing the prior written notice otherwise required by subdivision (d)."]
  -- CA:7063@RTC7063.201145510
  | .ca7063 =>
    ["(a) Notwithstanding any other provision of law, the board shall make available as a matter of public record each quarter a list of the 500 largest tax delinquencies in excess of one hundred thousand dollars ($100,000) under this part. For purposes of compiling the list, a tax delinquency means an amount owed to the board which is all of the following:",
    "(1) Based on a determination made under Article 2 (commencing with Section 6481) or Article 3 (commencing with Section 6511) of Chapter 5 deemed final pursuant to Article 5 (commencing with Section 6561) of Chapter 5, or that is “due and payable” under Article 4 (commencing with Section 6536) of Chapter 5, or self-assessed by the taxpayer.",
    "(2) Recorded as a notice of state tax lien pursuant to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code, in any county recorder’s office in this state.",
    "(3) For an amount of tax delinquent for more than 90 days.",
    "(b) For purposes of the list, a tax delinquency does not include any of the following and may not be included on the list:",
    "(1) A delinquency that is under litigation in a court of law.",
    "(2) A delinquency for which payment arrangements have been agreed to by both the taxpayer and the board and the taxpayer is in compliance with the arrangement.",
    "(3) A delinquency for which the taxpayer has filed for bankruptcy protection pursuant to Title 11 of the United States Code.",
    "(c) Each quarterly list shall, with respect to each delinquency, include all the following:",
    "(1) The name of the person or persons liable for payment of the tax and that person’s or persons’ last known address.",
    "(2) The amount of tax delinquency as shown on the notice or notices of state tax lien and any applicable interest or penalties, less any amounts paid.",
    "(3) The earliest date that a notice of state tax lien was filed.",
    "(4) The type of tax that is delinquent.",
    "(d) Prior to making a tax delinquency a matter of public record as required by this section, the board shall provide a preliminary written notice to the person or persons liable for the tax by certified mail, return receipt requested. If within 30 days after issuance of the notice, the person or persons do not remit the amount due or make arrangements with the board for payment of the amount due, the tax delinquency shall be included on the list.",
    "(e) The quarterly list described in subdivision (a) shall include the following:",
    "(1) The telephone number and address of the board office to contact if a person believes placement of his or her name on the list is in error.",
    "(2) The aggregate number of persons that have appeared on the list who have satisfied their delinquencies in their entirety and the dollar amounts, in the aggregate, that have been paid attributable to those delinquencies.",
    "(f) As promptly as feasible, but no later than 5 business days from the occurrence of any of the following, the board shall remove that taxpayer’s name from the list of tax delinquencies:",
    "(1) Tax delinquencies for which the person liable for the tax has contacted the board and resolution of the delinquency has been arranged.",
    "(2) Tax delinquencies for which the board has verified that an active bankruptcy proceeding has been initiated.",
    "(3) Tax delinquencies for which the board has verified that a bankruptcy proceeding has been completed and there are no assets available with which to pay the delinquent amount or amounts.",
    "(4) Tax delinquencies that the board has determined to be uncollectible.",
    "(g) A person whose delinquency appears on the quarterly list, and who satisfies that delinquency in whole or in part, may request the board to include in its quarterly list any payments that person made to satisfy the delinquency. Upon receipt of that request, the board shall include those payments on the list as promptly as feasible.",
    "(h) Notwithstanding subdivision (a), a person whose delinquency appeared on the quarterly list and whose name has been removed pursuant to paragraph (1) of subdivision (f) shall comply with the terms of the arranged resolution. If a person fails to do so, the board shall add that person’s name to the list of delinquencies without providing the prior written notice required by subdivision (d)."]
  -- CA:19571@RTC19571.201145515
  | .ca19571 =>
    ["(a) The Franchise Tax Board may disclose to state governmental licensing entities identifying information of persons appearing on the list of 500 largest tax delinquencies pursuant to Section 19195 for purposes of administering Section 494.5 of the Business and Professions Code. “Identifying information” means the name, social security number or taxpayer identification number, and the last known address of the persons appearing on the list of the 500 largest tax delinquencies.",
    "(b) Neither the state governmental licensing entity, nor any officer, employee, or agent, or former officer, employee, or agent of a state governmental licensing entity, may disclose or use any information obtained from the Franchise Tax Board pursuant to this section, except to administer Section 494.5 of the Business and Professions Code or to inform the public of the denial, refusal to renew, or suspension of a license or the issuance of a temporary license pursuant to Section 494.5 of the Business and Professions Code.",
    "(c) For purposes of this section, state governmental licensing entity means a state governmental licensing entity as defined in Section 494.5 of the Business and Professions Code."]
  -- CA:19572@RTC19572.201145516
  | .ca19572 =>
    ["(a) The Franchise Tax Board may disclose to state agencies identifying information of persons appearing on the list of the 500 largest tax delinquencies pursuant to Section 19195 for purposes of administering Section 10295.4 of the Public Contract Code. “Identifying information” means the name, social security number or taxpayer identification number, and the last known address of the persons appearing on the list of the 500 largest tax delinquencies.",
    "(b) A state agency, and any officer, employee, or agent, or former officer, employee, or agent of a state agency, shall not disclose or use any information obtained from the Franchise Tax Board, pursuant to this section, except to administer Section 10295.4 of Public Contract Code."]
  -- CA:7057@RTC7057.20114558
  | .ca7057 =>
    ["(a) The board may disclose to state governmental licensing entities identifying information of persons appearing on the list of the 500 largest tax delinquencies pursuant to Section 7063 for purposes of administering Section 494.5 of the Business and Professions Code. “Identifying information” means the name, social security number or taxpayer identification number, and the last known address of the persons appearing on the list of the 500 largest tax delinquencies.",
    "(b) Neither the state governmental licensing entity, nor any officer, employee, or agent, or former officer, employee, or agent of a state governmental licensing entity, may disclose or use any information obtained from the board pursuant to this section, except to administer Section 494.5 of the Business and Professions Code or to inform the public of the denial, refusal to renew, or suspension of a license or the issuance of a temporary license pursuant to Section 494.5 of the Business and Professions Code.",
    "(c) For purposes of this section, state governmental licensing entity means a state governmental licensing entity as defined in Section 494.5 of the Business and Professions Code."]
  -- CA:7057.5@RTC7057.5.20114559
  | .ca7057x5 =>
    ["(a) The board may disclose to state agencies identifying information of persons appearing on the list of the 500 largest tax delinquencies pursuant to Section 7063 for purposes of administering Section 10295.4 of the Public Contract Code. “Identifying information” means the name, social security number or taxpayer identification number, and the last known address of the persons appearing on the list of the 500 largest tax delinquencies.",
    "(b) A state agency, and any officer, employee, or agent, or former officer, employee, or agent of a state agency, shall not disclose or use any information obtained from the board, pursuant to this section, except to administer Section 10295.4 of the Public Contract Code."]
end TaxLaw.StateProcedureHistoricalCountyAidLaw
