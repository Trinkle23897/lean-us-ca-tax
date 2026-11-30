import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.CorporateEarningsReplacementInCaliforniaLaw
open Lean

inductive Code where
  | tax18415
  | tax18417
  | tax24941z5
  | tax24942
  | tax24943
  | tax24944
  | tax24945
  | tax24947
  | tax24949z1
  | tax24949z2
  | tax24949z5
  | tax24952
  | tax18032
  | tax24953
  | tax18041z5
  | tax24955
  | tax24343
  | tax24343z1
  | tax17201z2
  | tax24343z2
  | tax17269
  | tax24343z5
  | tax24344z5
  | tax17224
  | tax24345
  | tax24346
  | tax24347
  | tax24348
  | tax24349
  | tax24349z1
  | tax24350
  | tax24352z5
  | tax24353
  | tax24354z1
  | tax24356
  | tax24356z1
  | tax24357
  | tax24357z1
  | tax24357z2
  | tax24357z4
  | tax24357z7
  | tax24357z8
  | tax24357z9
  | tax24357z10
  | tax24358
  | tax24359
  | tax24359z1
  | tax24360
  | tax24361
  | tax24362
  | tax24363z5
  | tax24365
  | tax24368z1
  | tax17279z4
  | tax24369z4
  | tax24372z3
  | tax24372z5
  | tax24377
  | tax24382
  | tax24383
  | tax24404
  | tax24405
  | tax24406
  | tax24406z5
  | tax24414
  | tax17278
  | tax24415
  | us269
  | tax24431
  | us271
  | tax24434
  | us279
  | tax24438
  | us291
  | tax24449
  | tax24422
  | tax24422z3
  | tax17563z51
  | tax17282
  | tax24436z1
  | tax17274
  | tax24436z5
  | tax24440
  | tax24442
  | tax17299z9
  | tax24448
  | tax25101
  | tax25101z3
  | tax25106z5
  | tax25107
  | tax25120
  | tax25124
  | tax25125
  | tax25127
  | tax25128
  | tax25128z9
  | tax25133
  | tax25135
  | tax25136
  | tax25136z1
  | tax25137
  | tax25140
  | tax25141
  | tax25110
  | tax25111
  | tax25111z1
  | tax25112
  | tax25113
  | tax25114
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .tax18415 => "18415"
  | .tax18417 => "18417"
  | .tax24941z5 => "24941.5"
  | .tax24942 => "24942"
  | .tax24943 => "24943"
  | .tax24944 => "24944"
  | .tax24945 => "24945"
  | .tax24947 => "24947"
  | .tax24949z1 => "24949.1"
  | .tax24949z2 => "24949.2"
  | .tax24949z5 => "24949.5"
  | .tax24952 => "24952"
  | .tax18032 => "18032"
  | .tax24953 => "24953"
  | .tax18041z5 => "18041.5"
  | .tax24955 => "24955"
  | .tax24343 => "24343"
  | .tax24343z1 => "24343.1"
  | .tax17201z2 => "17201.2"
  | .tax24343z2 => "24343.2"
  | .tax17269 => "17269"
  | .tax24343z5 => "24343.5"
  | .tax24344z5 => "24344.5"
  | .tax17224 => "17224"
  | .tax24345 => "24345"
  | .tax24346 => "24346"
  | .tax24347 => "24347"
  | .tax24348 => "24348"
  | .tax24349 => "24349"
  | .tax24349z1 => "24349.1"
  | .tax24350 => "24350"
  | .tax24352z5 => "24352.5"
  | .tax24353 => "24353"
  | .tax24354z1 => "24354.1"
  | .tax24356 => "24356"
  | .tax24356z1 => "24356.1"
  | .tax24357 => "24357"
  | .tax24357z1 => "24357.1"
  | .tax24357z2 => "24357.2"
  | .tax24357z4 => "24357.4"
  | .tax24357z7 => "24357.7"
  | .tax24357z8 => "24357.8"
  | .tax24357z9 => "24357.9"
  | .tax24357z10 => "24357.10"
  | .tax24358 => "24358"
  | .tax24359 => "24359"
  | .tax24359z1 => "24359.1"
  | .tax24360 => "24360"
  | .tax24361 => "24361"
  | .tax24362 => "24362"
  | .tax24363z5 => "24363.5"
  | .tax24365 => "24365"
  | .tax24368z1 => "24368.1"
  | .tax17279z4 => "17279.4"
  | .tax24369z4 => "24369.4"
  | .tax24372z3 => "24372.3"
  | .tax24372z5 => "24372.5"
  | .tax24377 => "24377"
  | .tax24382 => "24382"
  | .tax24383 => "24383"
  | .tax24404 => "24404"
  | .tax24405 => "24405"
  | .tax24406 => "24406"
  | .tax24406z5 => "24406.5"
  | .tax24414 => "24414"
  | .tax17278 => "17278"
  | .tax24415 => "24415"
  | .us269 => "US:269"
  | .tax24431 => "24431"
  | .us271 => "US:271"
  | .tax24434 => "24434"
  | .us279 => "US:279"
  | .tax24438 => "24438"
  | .us291 => "US:291"
  | .tax24449 => "24449"
  | .tax24422 => "24422"
  | .tax24422z3 => "24422.3"
  | .tax17563z51 => "17563.51"
  | .tax17282 => "17282"
  | .tax24436z1 => "24436.1"
  | .tax17274 => "17274"
  | .tax24436z5 => "24436.5"
  | .tax24440 => "24440"
  | .tax24442 => "24442"
  | .tax17299z9 => "17299.9"
  | .tax24448 => "24448"
  | .tax25101 => "25101"
  | .tax25101z3 => "25101.3"
  | .tax25106z5 => "25106.5"
  | .tax25107 => "25107"
  | .tax25120 => "25120"
  | .tax25124 => "25124"
  | .tax25125 => "25125"
  | .tax25127 => "25127"
  | .tax25128 => "25128"
  | .tax25128z9 => "25128.9"
  | .tax25133 => "25133"
  | .tax25135 => "25135"
  | .tax25136 => "25136"
  | .tax25136z1 => "25136.1"
  | .tax25137 => "25137"
  | .tax25140 => "25140"
  | .tax25141 => "25141"
  | .tax25110 => "25110"
  | .tax25111 => "25111"
  | .tax25111z1 => "25111.1"
  | .tax25112 => "25112"
  | .tax25113 => "25113"
  | .tax25114 => "25114"

def Code.words : Code → List String
  -- CA:18415@RTC18415.20008624
  | .tax18415 =>
    ["Unless otherwise specifically provided therein, the provisions of any act:",
    "(a) That affect the imposition or computation of taxes, additions to tax other than Sections 19136 or 19142, penalties, or the allowance of credits against the tax, shall be applied to taxable years beginning on or after January 1 of the year in which the act takes effect.",
    "(b) That change the provisions of Sections 19023 to 19027, inclusive, (relating to payment of estimated tax) or Section 19136 or Sections 19142 to 19151, inclusive, (relating to underpayment of estimated tax) shall be applied to taxable years beginning on or after January 1 of the year immediately after the year in which the act takes effect.",
    "(c) That otherwise affect the provisions of this part shall be applied on and after the date the act takes effect."]
  -- CA:18417@RTC18417.20015437
  | .tax18417 =>
    ["Provisions in other codes or general law statutes that are related to this part include all of the following:",
    "(a) Chapter 20.6 (commencing with Section 9891) of Division 3 of the Business and Professions Code, relating to tax preparers.",
    "(b) Sections 1502, 2204 to 2206, inclusive, 6210, 6810, 8210, and 8810 of the Corporations Code, relating to the corporation officer statement penalty.",
    "(c) Section 2104 of the Corporations Code, which prevents the application of any provision of this part against any foreign lending institution whose activities in this state are limited to those described in subdivision (d) of Section 191 of the Corporations Code.",
    "(d) Sections 15700 to 15702.1, inclusive, of the Government Code, relating to the Franchise Tax Board.",
    "(e) Part 10 (commencing with Section 17001) of this division, relating to the Personal Income Tax Law.",
    "(f) Part 10.5 (commencing with Section 20501) of this division, relating to the Senior Citizens Property Tax Assistance and Postponement Law.",
    "(g) Part 10.7 (commencing with Section 21001) of this division, relating to the Taxpayers’ Bill of Rights.",
    "(h) Part 11 (commencing with Section 23001) of this division, relating to the Corporation Tax Law."]
  -- CA:24941.5@RTC24941.5.20193935
  | .tax24941z5 =>
    ["(a) The amendments made by Section 13303(a) and (b) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 1031 of the Internal Revenue Code, relating to Exchange of real property held for productive use or investment, shall apply, subject to subdivision (b).",
    "(b) (1) This section shall apply to exchanges completed after January 10, 2019.",
    "(2) This section shall not apply to an exchange where the property to be disposed of by the taxpayer in the exchange is disposed of by that taxpayer on or before January 10, 2019, or where the property to be received by the taxpayer in the exchange is received by that taxpayer on or before January 10, 2019."]
  -- CA:24942@RTC24942.20023558
  | .tax24942 =>
    ["(a) No gain or loss shall be recognized to a corporation on the receipt of money or other property in exchange for stock (including treasury stock) of that corporation. No gain or loss shall be recognized by a corporation with respect to any lapse or acquisition of an option, or with respect to a securities futures contract (as defined in Section 1234B of the Internal Revenue Code, to buy or sell its stock (including treasury stock).",
    "(b) For basis of property acquired by a corporation in certain exchanges for its stock, see Sections 24552 to 24554, inclusive."]
  -- CA:24943@RTC24943.2000862202
  | .tax24943 =>
    ["If property (as a result of its destruction in whole or in part, theft, seizure, or requisition or condemnation or threat or imminence thereof) is compulsorily or involuntarily converted—",
    "(a) Into property similar or related in service or use to the property so converted, no gain shall be recognized.",
    "(b) Into money, and the disposition of the converted property occurred before January 1, 1953, no gain shall be recognized if such money is forthwith in good faith, under regulations prescribed by the Franchise Tax Board, expended in the acquisition of other property similar or related in service or use to the property so converted, or in the acquisition of control of a corporation owning such other property, or in the establishment of a replacement fund. If any part of the money is not so expended, the gain shall be recognized to the extent of the money which is not so expended (regardless of whether such money is received in one or more taxable years and regardless of whether or not the money which is not so expended constitutes gain). For purposes of this subsection and Section 24944, the term “disposition of the converted property” means the destruction, theft, seizure, requisition, or condemnation of the converted property, or the sale or exchange of such property under threat or imminence of requisition or condemnation.",
    "For purposes of this section and Section 24944, the term “control” means the ownership of stock possessing at least 80 percent of the total combined voting power of all classes of stock entitled to vote and at least 80 percent of the total number of shares of all other classes of stock of the corporation."]
  -- CA:24944@RTC24944.2000862203
  | .tax24944 =>
    ["If property (as a result of its destruction in whole or in part, theft, seizure, or requisition or condemnation or threat or imminence thereof) is compulsorily or involuntarily converted into money or into property not similar or related in service or use to the converted property, and the disposition of the converted property (as defined in subdivision (b) of Section 24943) occurred after December 31, 1952, the gain (if any) shall be recognized except to the extent hereinafter provided in this section:",
    "(a) If the taxpayer during the period specified in subdivision (b), for the purpose of replacing the property so converted, purchases other property similar or related in service or use to the property so converted, or purchases stock in the acquisition of control of a corporation owning such other property, at the election of the taxpayer the gain shall be recognized only to the extent that the amount realized upon such conversion (regardless of whether such amount is received in one or more taxable years) exceeds the cost of such other property or such stock. Such election shall be made at such time and in such manner as the Franchise Tax Board may by regulations prescribe. For purposes of this subdivision—",
    "(1) No property or stock acquired before the disposition of the converted property shall be considered to have been acquired for the purpose of replacing such converted property unless held by the taxpayer on the date of such disposition; and",
    "(2) The taxpayer shall be considered to have purchased property or stock only if, but for the provisions of Section 24947, the unadjusted basis of such property or stock would be its cost within the meaning of Section 24912.",
    "(b) The period referred to in subdivision (a) shall be the period beginning with the date of the disposition of the converted property, or the earliest date of the threat or imminence of requisition or condemnation of the converted property, whichever is the earlier, and ending—",
    "(1) Two years after the close of the first taxable year in which any part of the gain upon the conversion is realized; or",
    "(2) Subject to such terms and conditions as may be specified by the Franchise Tax Board, at the close of such later date as the Franchise Tax Board may designate on application by the taxpayer. Such application shall be made at such time and in such manner as the Franchise Tax Board may by regulations prescribe.",
    "(c) For purposes of this section and Section 24943, replacement property “similar or related in service or use” shall include, in the case of a nonprofit water utility corporation, personal property used for the transmission or storage of water."]
  -- CA:24945@RTC24945.2000862204
  | .tax24945 =>
    ["If a taxpayer has made the election provided in Section 24944(a), then—",
    "(a) The statutory period for the assessment of any deficiency, for any taxable year in which any part of the gain on such conversion is realized, attributable to such gain shall not expire prior to the expiration of four years from the date the Franchise Tax Board is notified by the taxpayer (in such manner as the Franchise Tax Board may by regulations prescribe) of the replacement of the converted property or of an intention not to replace; and",
    "(b) Such deficiency may be assessed before the expiration of such four-year period notwithstanding the provisions of any other law or rule of law which would otherwise prevent such assessment."]
  -- CA:24947@RTC24947.199761198
  | .tax24947 =>
    ["(a) Section 1033(b) of the Internal Revenue Code, relating to basis of property acquired through involuntary conversion, shall apply, except as otherwise provided.",
    "(b) Section 1033(b)(1) of the Internal Revenue Code is modified by substituting “subdivision (a) of Section 24943” in lieu of “subsection (a)(1).”",
    "(c) Section 1033(b)(2) of the Internal Revenue Code is modified by substituting “subdivision (b) of Section 24943” in lieu of “subsection (a)(2).”",
    "(d) Section 1033(b)(3) of the Internal Revenue Code is modified by substituting “subdivision (b) of Section 24943” in lieu of “subsection (a)(2)(E).”"]
  -- CA:24949.1@RTC24949.1.200569174
  | .tax24949z1 =>
    ["(a) For purposes of this part, the sale or exchange of livestock (other than poultry) held by a taxpayer for draft, breeding, or dairy purposes in excess of the number the taxpayer would sell if he or she followed his or her usual business practices shall be treated as an involuntary conversion to which Sections 24943 to 24949, inclusive, apply if the livestock are sold or exchanged by the taxpayer solely on account of drought, flood, or other weather-related conditions.",
    "(b) (1) In the case of drought, flood, or other weather-related conditions described in subdivision (a) that result in the area being designated as eligible for assistance by the federal government, subdivision (b) of Section 24944 shall be applied with respect to any converted property by substituting “four years” for “two years.”",
    "(2) The Franchise Tax Board may extend the period for replacement under Sections 24943 to 24949, inclusive (after the application of paragraph (1)), for the additional time as the Franchise Tax Board determines appropriate if the weather-related conditions that resulted in the application of paragraph (1) continue for more than three years."]
  -- CA:24949.2@RTC24949.2.19844516
  | .tax24949z2 =>
    ["(a) For purposes of Sections 24943 through 24945, if real property (not including stock in trade or other property held primarily for sale) held for productive use in trade or business or for investment is (as a result of its seizure, requisition, or condemnation, or threat or imminence thereof) compulsorily or involuntarily converted, property of a like kind to be held either for productive use in trade or business or for investment shall be treated as property similar or related in service or use to the property so converted.",
    "(b) (1) Subdivision (a) shall not apply to the purchase of stock in the acquisition of control of a corporation described in subdivision (a) of Section 24944.",
    "(2) Subdivision (a) shall apply with respect to the compulsory or involuntary conversion of any real property only if the disposition of the converted property (within the meaning of subdivision (b) of Section 24943) occurs after December 31, 1960.",
    "(c) (1) A taxpayer may elect, at such time and in such manner as the Franchise Tax Board may prescribe, to treat property which constitutes an outdoor advertising display as real property for purposes of this part with respect to which an election under Section 24356.2 (relating to election to expense certain depreciable business assets) is in effect.",
    "(2) An election made under paragraph (1) may not be revoked without the consent of the Franchise Tax Board.",
    "(3) For purposes of this subdivision, the term “outdoor advertising display” means a rigidly assembled sign, display, or device permanently affixed to the ground or permanently attached to a building or other inherently permanent structure constituting, or used for the display of, a commercial or other advertisement to the public.",
    "(4) For purposes of this subdivision, an interest in real property purchased as replacement property for a compulsorily or involuntarily converted outdoor advertising display defined in paragraph (3) (and treated by the taxpayer as real property) shall be considered property of a like kind as the property converted without regard to whether the taxpayer’s interest in the replacement property is the same kind of interest the taxpayer held in the converted property.",
    "(d) In the case of a compulsory or involuntary conversion described in subdivision (a), paragraph (1) of subdivision (b) of Section 24944 shall be applied by substituting “three years” for “two years.”",
    "(e) Subdivision (d) shall apply with respect to any disposition of converted property (within the meaning of Section 24944) after December 31, 1976."]
  -- CA:24949.5@RTC24949.5.20101478
  | .tax24949z5 =>
    ["(a) For purposes of Sections 24943 through 24946, Section 1033(h) of the Internal Revenue Code, relating to special rules for property damaged by federally declared disasters, shall apply, except as otherwise provided.",
    "(b) For purposes of Sections 24943 through 24946, Section 1033(i) of the Internal Revenue Code, relating to replacement property must be acquired from unrelated person in certain cases, shall apply, except as otherwise provided.",
    "(c) For purposes of Sections 24943 through 24946, Section 1033(j) of the Internal Revenue Code, relating to sales or exchanges to implement microwave relocation policy, shall apply, except as otherwise provided.",
    "(d) For purposes of Sections 24943 to 24946, inclusive, Section 1033(k) of the Internal Revenue Code, relating to sales or exchanges under certain hazard mitigation programs, shall apply, except as otherwise provided."]
  -- CA:24952@RTC24952.2000862207
  | .tax24952 =>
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
  -- CA:18032@RTC18032.2013264
  | .tax18032 =>
    ["(a) If gain or loss from the exchange of property in this state of a taxpayer is not recognized under this part because of Section 1031 of the Internal Revenue Code, relating to exchange of property held for productive use or investment, for a taxable year and the property acquired in that exchange is located outside of this state, the taxpayer shall file an information return with the Franchise Tax Board for the taxable year of the exchange and for each subsequent taxable year in which the gain or loss from that exchange has not been recognized, in the form and manner prescribed by the Franchise Tax Board.",
    "(b) If a taxpayer fails to file an information return required pursuant to subdivision (a), and fails to file a return required under Part 10.2 (commencing with Section 18401), the Franchise Tax Board may make an estimate of the net income, from any available information, including the amount of gain described in subdivision (a), and may propose to assess the amount of tax, interest, and penalties due in the same manner as Section 19087.",
    "(c) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section.",
    "(d) This section shall apply to exchanges of property that occur in taxable years beginning on or after January 1, 2014."]
  -- CA:24953@RTC24953.2013265
  | .tax24953 =>
    ["(a) If gain or loss from the exchange of property in this state of a taxpayer is not recognized under this part because of Section 1031 of the Internal Revenue Code, relating to exchange of property held for productive use or investment, for a taxable year and the property acquired in that exchange is located outside of this state, the taxpayer shall file an information return with the Franchise Tax Board for the taxable year of the exchange and for each subsequent taxable year in which the gain or loss from that exchange has not been recognized, in the form and manner prescribed by the Franchise Tax Board.",
    "(b) If a taxpayer fails to file an information return required pursuant to subdivision (a), and fails to file a return required under Part 10.2 (commencing with Section 18401), the Franchise Tax Board may make an estimate of the net income, from any available information, including the amount of gain described in subdivision (a), and may propose to assess the amount of tax, interest, and penalties due in the same manner as Section 19087.",
    "(c) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section.",
    "(d) This section shall apply to exchanges of property that occur in taxable years beginning on or after January 1, 2014."]
  -- CA:18041.5@RTC18041.5.199014363
  | .tax18041z5 =>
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
  | .tax24955 =>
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
  -- CA:24343@RTC24343.20193922
  | .tax24343 =>
    ["(a) Section 162 of the Internal Revenue Code, relating to trade or business expenses, shall apply, except as otherwise provided.",
    "(b) For purposes of applying Section 162 of the Internal Revenue Code, any references to Section 170 of the Internal Revenue Code shall be modified to refer to Sections 24357 to 24359.1, inclusive, of this part.",
    "(c) (1) The amendments made by Section 13601(a), (b), (c), and (d) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 162(m) of the Internal Revenue Code, relating to certain excessive employee remuneration, shall apply, except as otherwise provided.",
    "(2) The amendments made by Section 13601(e)(2) of the Tax Cuts and Jobs Act (Public Law 115-97), relating to exception for binding contracts, shall apply, and is modified by substituting “March 31, 2019” for “November 2, 2017.”"]
  -- CA:24343.1@RTC24343.1.20193923
  | .tax24343z1 =>
    ["(a) The amendments made by Section 13531(a) of the Tax Cuts and Jobs Act (Public Law 115-97) to add Section 162(r) to the Internal Revenue Code, relating to the disallowance of FDIC premiums paid by certain large financial institutions, shall apply, except as otherwise provided.",
    "(b) For purposes of this section, Article 9 (commencing with Section 23361) of Chapter 2 of Part 11 shall not apply."]
  -- CA:17201.2@RTC17201.2.2019398
  | .tax17201z2 =>
    ["(a) The amendments made by Section 13531(a) of the Tax Cuts and Jobs Act (Public Law 115-97) to add Section 162(r) to the Internal Revenue Code, relating to the disallowance of FDIC premiums paid by certain large financial institutions, shall apply, except as otherwise provided.",
    "(b) For purposes of this section, Article 9 (commencing with Section 23361) of Chapter 2 of Part 11 shall not apply."]
  -- CA:24343.2@RTC24343.2.201126123
  | .tax24343z2 =>
    ["Whereas, the people of the State of California desire to promote and achieve tax equity and fairness among all the state’s citizens and further desire to conform to the public policy of nondiscrimination, the Legislature hereby enacts the following for these reasons and for no other purpose:",
    "(a) No deduction shall be allowed under Section 24343 for expenses incurred by a taxpayer with respect to expenditures made at, or payments made to, a club which restricts membership or the use of its services or facilities on the basis of ancestry or any characteristic listed or defined in Section 11135 of the Government Code, except for genetic information.",
    "(b) A club described in subdivision (a) holding an alcoholic beverage license pursuant to Division 9 (commencing with Section 23000) of the Business and Professions Code, except a club holding an alcoholic beverage license pursuant to Section 23425 thereof, shall provide on each receipt furnished to a taxpayer a printed statement as follows:",
    "“The expenditures covered by this receipt are nondeductible for state income tax purposes or franchise tax purposes.”",
    "(c) For purposes of this section:",
    "(1) “Expenses” means those expenses otherwise deductible under Section 24343, except for subdivision (a), and includes, but is not limited to, club membership dues and assessments, food and beverage expenses, expenses for services furnished by the club, and reimbursements or salary adjustments to officers or employees for any of the preceding expenses.",
    "(2) “Club” means a club as defined in Division 9 (commencing with Section 23000) of the Business and Professions Code, except a club as defined in Section 23425 thereof."]
  -- CA:17269@RTC17269.201126122
  | .tax17269 =>
    ["Whereas, the people of the State of California desire to promote and achieve tax equity and fairness among all the state’s citizens and further desire to conform to the public policy of nondiscrimination, the Legislature hereby enacts the following for these reasons and for no other purpose:",
    "(a) The provisions of Section 162(a) of the Internal Revenue Code shall not be applicable to expenses incurred by a taxpayer with respect to expenditures made at, or payments made to, a club which restricts membership or the use of its services or facilities on the basis of ancestry or any characteristic listed or defined in Section 11135 of the Government Code, except for genetic information.",
    "(b) A club described in subdivision (a) holding an alcoholic beverage license pursuant to Division 9 (commencing with Section 23000) of the Business and Professions Code, except a club holding an alcoholic beverage license pursuant to Section 23425 thereof, shall provide on each receipt furnished to a taxpayer a printed statement as follows:",
    "“The expenditures covered by this receipt are nondeductible for state income tax purposes or franchise tax purposes.”",
    "(c) For purposes of this section:",
    "(1) “Expenses” means those expenses otherwise deductible under Section 162(a) of the Internal Revenue Code, except for subdivision (a), and includes, but is not limited to, club membership dues and assessments, food and beverage expenses, expenses for services furnished by the club, and reimbursements or salary adjustments to officers or employees for any of the preceding expenses.",
    "(2) “Club” means a club as defined in Division 9 (commencing with Section 23000) of the Business and Professions Code, except a club as defined in Section 23425 thereof."]
  -- CA:24343.5@RTC24343.5.2000862123
  | .tax24343z5 =>
    ["(a) In addition to the deduction allowed by Section 24343, a deduction shall be allowed to an employer as an ordinary and necessary expense paid or incurred during the taxable year in carrying on any trade or business for those expenses involved in any of the following ridesharing arrangements:",
    "(1) Subsidizing employees commuting in vanpools.",
    "(2) Subsidizing employees commuting in private commuter buses or buspools.",
    "(3) Subsidizing monthly transit passes for its employees or for use by the employee’s dependents, except that no deduction shall be allowed for transit passes issued for the use of elementary and secondary school students.",
    "(4) Subsidizing employees commuting in subscription taxipools.",
    "(5) Subsidizing employees commuting in a carpool.",
    "(6) In the case of an employer who offers free parking to its employees, offering a cash equivalent to employees who do not require parking, including a parking cash-out program, as defined by subdivision (f) of Section 65088.1 of the Government Code.",
    "(7) Providing free or preferential parking to carpools, vanpools, or any other vehicle used in a ridesharing arrangement.",
    "(8) Making facility improvements to encourage employees, for the purpose of commuting from their homes, to participate in ridesharing arrangements, to use bicycles, or to walk. These facility improvements may include, but are not limited to, any of the following: the construction of bus shelters; the installation of bicycle racks and other bicycle-related facilities, such as showers and locker rooms; and parking lot modifications to provide carpools, vanpools, or buspools with preferential treatment. The cost of these facility improvements shall be allowed as a depreciation deduction. Notwithstanding subdivision (c), the depreciation deduction shall be allowable over a 36-month period.",
    "(9) Providing company commuter van or bus service to its employees and to others for commuting from their homes, but not for transportation required as part of the employer’s business activities, except as otherwise provided in this section. The capital costs of providing this service shall not be an eligible deduction under this section.",
    "(10) Providing to employees transportation services which are required as part of the employer’s business activities to the extent that the transportation would be provided by employees without reimbursement in the absence of an employer-sponsored ridesharing incentive program. The capital costs of providing this service shall not be an eligible deduction under this section.",
    "(b) For purposes of this section:",
    "(1) “Employer” means either of the following:",
    "(A) A taxpayer for whom services are performed by employees, except entities which are not subject to tax under this part.",
    "(B) A taxpayer which is a private or public educational institution which enrolls students at higher than the secondary level.",
    "(2) “Employee” means either of the following:",
    "(A) An individual who performs service for an employer for more than eight hours per week for remuneration.",
    "(B) Any commuting student, as defined in paragraph (3).",
    "(3) “Commuting student” means a registered full-time student at a college, university, or other postsecondary educational institution, who lives apart from the property which is designated as the “employment site” for the purpose of this section, and who travels between his or her residence and the designated employment site on a regular, though not necessarily daily, basis.",
    "(4) “Employer-sponsored ridesharing incentive program” means a program undertaken by an employer either alone or in cooperation with other employers to encourage or provide, or both, fiscal other incentives to employees to make the home-to-work commute trip by any mode other than the single-occupant motor vehicle.",
    "(5) “Company commuter bus or van” means a highway vehicle which meets all of the following criteria:",
    "(A) Has at least seven or more persons commuting on a daily basis to and from work.",
    "(B) At least 50 percent of the mileage of which can be reasonably expected to be used for the purpose of transporting employees to and from work.",
    "(C) Is acquired by the taxpayer on or after the date of enactment of this legislation.",
    "(6) “Vanpool” means seven or more persons commuting on a daily basis to and from work by means of a vehicle with a seating arrangement designed to carry 7 to 15 adult persons.",
    "(7) “Monthly transit pass” means any bulk purchase of transit rides that entitles the purchaser to 40 or more rides per month, whether at a discount rate or the base fare rate.",
    "(8) “Transit” means transportation service for use by the general public that utilizes buses, railcars, or ferries with a seating capacity of 16 or more persons.",
    "(9) “Subscription taxipool” means a type of service in which employers or groups of employees contract with a public or private taxi operator to provide daily commuter service for a group of preassembled subscribers on a prepaid or daily-fare basis, following a relatively fixed route and schedule tailored to meet the needs of the subscribers.",
    "(10) “Ridesharing arrangement” means the transportation of persons in a motor vehicle where that transportation is incidental to another purpose of the driver. The term includes ridesharing arrangements known as carpools, vanpools, and buspools.",
    "(11) “Carpool” means two or more persons commuting on a daily basis to and from work by means of a vehicle with a seating arrangement designed to carry less than seven adults, including the driver.",
    "(12) “Buspool” means 16 or more persons commuting on a daily basis to and from work by means of a vehicle with a seating arrangement designed to carry more than 15 adult passengers.",
    "(13) “Private commuter bus” means a highway vehicle which meets all of the following criteria:",
    "(A) Has a seating capacity of at least seven adults, including the driver.",
    "(B) At least 50 percent of the mileage of which can be reasonably expected to be used for the purpose of transporting employees to and from work.",
    "(C) Is acquired by the taxpayer on or after the date of enactment of this section.",
    "(D) With respect to which the taxpayer makes an election under this paragraph on its return for the taxable year in which the vehicle is placed in service."]
  -- CA:24344.5@RTC24344.5.2000862126
  | .tax24344z5 =>
    ["(a) A deduction, determined in accordance with Section 163(e) of the Internal Revenue Code, shall be allowed to the issuer of an original issue discount bond.",
    "(b) For taxable years beginning on or after January 1, 1987, and before the taxable year in which the debt obligation matures or is sold, exchanged, or otherwise disposed, the amount deductible under this part shall be the same as the amount deductible on the federal tax return.",
    "(c) The difference between the amount deductible on the federal tax return and the amount allowable under this part, with respect to obligations issued after December 31, 1984, for taxable years beginning before January 1, 1987, shall be allowed as a deduction in the taxable year in which the debt obligation matures or is sold, exchanged, or otherwise disposed.",
    "(d) The provisions of Section 7202(c) of Public Law 101-239, relating to the effective date for treatment of certain high yield original issue discount obligations, shall apply."]
  -- CA:17224@RTC17224.19904529
  | .tax17224 =>
    ["Section 163(e) of the Internal Revenue Code is modified as follows:",
    "(a) For taxable years beginning on or after January 1, 1987, and before the taxable year in which the debt obligation matures or is sold, exchanged, or otherwise disposed, the amount deductible under this part is the same as the amount deductible on the federal tax return.",
    "(b) The difference between the amount deductible on the federal tax return and the amount allowable under this part, with respect to obligations issued after December 31, 1984, for taxable years beginning before January 1, 1987, shall be allowed as a deduction in the taxable year in which the debt obligation matures or is sold, exchanged, or otherwise disposed.",
    "(c) The provisions of Section 7202(c) of Public Law 101-239, relating to the effective date for treatment of certain high yield original issue discount obligations, shall apply."]
  -- CA:24345@RTC24345.2000862128
  | .tax24345 =>
    ["A deduction shall be allowed for taxes or licenses paid or accrued during the taxable year, except:",
    "(a) Taxes paid to the state under this part.",
    "(b) Taxes on or according to or measured by income or profits paid or accrued within the taxable year imposed by the authority of any of the following:",
    "(1) The Government of the United States or any foreign country.",
    "(2) Any state, territory, county, school district, municipality, or other taxing subdivision of any state or territory.",
    "(c) Taxes assessed against local benefits of a kind tending to increase the value of the property assessed, but this does not exclude the allowance as a deduction of so much of the taxes assessed against local benefits as is properly allocable to maintenance or interest charges. Nor does this exclude the allowance of any irrigation or other water district taxes or assessments which are levied for the payment of the principal of any improvement or other bonds for which a general assessment on all lands within the district is levied as distinguished from a special assessment levied on part of the area within the district.",
    "(d) Federal stamp taxes (not described in subdivision (b) or (c)); but this subdivision shall not prevent such taxes from being deducted under Section 24343 (relating to trade or business expenses).",
    "(e) State and local general sales or use taxes. However, there shall be allowed as a deduction, state and local sales or use taxes which are paid or accrued within the taxable year in carrying on a trade or business or an activity described in Section 212 of the Internal Revenue Code (relating to expenses for production of income). Notwithstanding the preceding sentence, any sales or use tax (except where a tax credit is claimed under Section 23612.2) which is paid or accrued by the taxpayer in connection with an acquisition or disposition of property shall be treated as part of the cost of the acquired property or, in the case of a disposition, as a reduction in the amount realized on the disposition.",
    "(f) For purposes of subdivision (b), “taxes on or according to or measure by income” shall include any taxes imposed on a dividend that is eliminated from the income of the recipient under Section 25106."]
  -- CA:24346@RTC24346.2000862129
  | .tax24346 =>
    ["(a) For purposes of subdivision (a) of Section 24345, if real property is sold during any real property tax year, then—",
    "(1) So much of the real property tax as is properly allocable to that part of the year which ends on the day before the date of the sale shall be treated as a tax imposed on the seller; and",
    "(2) So much of that tax as is properly allocable to that part of the year which begins on the date of the sale shall be treated as a tax imposed on the purchaser.",
    "(b) (1) In the case of any sale of real property; if—",
    "(A) A corporation may not, by reason of its method of accounting, deduct any amount for taxes unless paid; and",
    "(B) The other party to the sale is (under the law imposing the real property tax) liable for the real property tax for the real property tax year;",
    "then for purposes of subdivision (a) of Section 24345 the corporation shall be treated as having paid, on the date of the sale, so much of the tax as, under subdivision (a), is treated as imposed on the corporation. For purposes of the preceding sentence, if neither party is liable for the tax, then the party holding the property at the time the tax becomes a lien on the property shall be considered liable for the real property tax for the real property tax year.",
    "(2) Subdivision (a) shall apply to taxable years beginning after December 31, 1960, but only in the case of sales after December 31, 1960.",
    "(3) Subdivision (a) shall not apply to any real property tax, to the extent that the tax was allowable as a deduction under the Bank and Corporation Tax Law of 1954 to the seller for a taxable year which began before January 1, 1961.",
    "(4) In the case of any sale of real property, if the corporation’s net income for the taxable year during which the sale occurs is computed under an accrual method of accounting, and if no election under subdivision (b) of Section 24681 (relating to the accrual of real property taxes) applies, then, for purposes of subdivision (a) of Section 24345, that portion of the tax that—",
    "(A) Is treated, under subdivision (a), as imposed on the corporation; and",
    "(B) May not, by reason of the corporation’s method of accounting, be deducted by the corporation for any taxable year,",
    "shall be treated as having accrued on the date of the sale."]
  -- CA:24347@RTC24347.2000862130
  | .tax24347 =>
    ["For taxable years beginning on or after January 1, 1990, all of the following shall apply:",
    "(a) Section 165 of the Internal Revenue Code, relating to losses.",
    "(b) Section 166 of the Internal Revenue Code, relating to bad debts, except that the deduction of a savings and loan association, bank or financial corporation shall be determined under Section 24348.",
    "(c) (1) Section 582 of the Internal Revenue Code, relating to bad debts, losses, and gains with respect to securities held by financial institutions.",
    "(2) Section 582(c)(2)(C) of the Internal Revenue Code, relating to limitations on foreign banks, but only to foreign corporations that have in effect for the taxable year a water’s edge election under Section 25110."]
  -- CA:24348@RTC24348.20024889
  | .tax24348 =>
    ["(a) There shall be allowed as a deduction either of the following:",
    "(1) Debts which become worthless within the taxable year in an amount not in excess of the part charged off within that taxable year.",
    "(2) In the case of a bank (as defined in Section 581 of the Internal Revenue Code), in lieu of any deduction under paragraph (1), in the discretion of the Franchise Tax Board, a reasonable addition to a reserve for bad debts determined in accordance with Section 585 of the Internal Revenue Code, relating to reserves for losses on loans of banks, except as otherwise provided.",
    "(b) When satisfied that a debt is recoverable in part only, the Franchise Tax Board may allow that debt, in an amount not in excess of the part charged off within the taxable year, as a deduction; provided, however, that if a portion of a debt is claimed and allowed as a deduction in any year, no deduction shall be allowed in any subsequent year for any portion of the debt which in any prior year was charged off, regardless of whether claimed as a deduction in that prior year.",
    "(c) (1) The amendments to this section made by the act adding this subdivision shall apply only to taxable years beginning on or after January 1, 2002.",
    "(2) In the case of any bank, savings and loan association, or financial corporation (whether a taxpayer or a member of a combined reporting group) that maintained a reserve for bad debts for the last taxable year beginning before January 1, 2002, and that is required by the amendments to this section made by the act adding this subdivision to change its method of computing reserves for bad debts, all of the following shall apply:",
    "(A) That change shall be treated as a change in a method of accounting.",
    "(B) That change shall be treated as initiated by the bank, savings and loan association, or financial corporation (whether a taxpayer or a member of a combined reporting group).",
    "(C) That change shall be treated as made with the consent of the Franchise Tax Board.",
    "(D) The net amount of adjustments required by Article 6 (commencing with Section 24721) of Chapter 13 to be taken into account by the bank, savings and loan association, or financial corporation (whether a taxpayer or a member of a combined reporting group):",
    "(i) Shall be determined by taking into account only 50 percent of the “applicable excess reserves” (as defined in subdivision (d)), and",
    "(ii) As so determined, shall be taken into account on the last day of the first taxable year beginning on or after January 1, 2002.",
    "(iii) The amount of “applicable excess reserves” in excess of the amount taken into account under clause (i) of this subparagraph shall be reduced to zero and shall not be taken into account for purposes of this part.",
    "(d) (1) In the case of a large bank (as defined in Section 585(c)(2) of the Internal Revenue Code), or a financial corporation that is not allowed to use the reserve for bad debts under Section 585 of the Internal Revenue Code, the term “applicable excess reserves” means the balance of the reserves described in former subparagraph (B) of paragraph (1) of subdivision (a) (prior to the amendments made by the act adding this subdivision) as of the close of the last taxable year beginning before January 1, 2002.",
    "(2) In all other cases, the term “applicable excess reserves” shall be zero and shall not be taken into account for purposes of this part.",
    "(e) The amount of “applicable excess reserves” not taken into account pursuant to clause (iii) of subparagraph (D) of paragraph (2) of subdivision (c) or paragraph (2) of subdivision (d) shall not affect the amount of the allowable deduction under paragraph (1) of subdivision (a)."]
  -- CA:24349@RTC24349.200569160
  | .tax24349 =>
    ["(a) There shall be allowed as a depreciation deduction a reasonable allowance for the exhaustion, wear and tear (including a reasonable allowance for obsolescence)—",
    "(1) Of property used in the trade or business; or",
    "(2) Of property held for the production of income.",
    "(b) Except as otherwise provided in subdivision (c), for taxable years ending after December 31, 1958, the term “reasonable allowance” as used in subdivision (a) shall include, but shall not be limited to, an allowance computed in accordance with regulations prescribed by the Franchise Tax Board, under any of the following methods:",
    "(1) The straight-line method.",
    "(2) The declining balance method, using a rate not exceeding twice the rate that would have been used had the annual allowance been computed under the method described in paragraph (1).",
    "(3) The sum of the years-digits method.",
    "(4) Any other consistent method productive of an annual allowance that, when added to all allowances for the period commencing with the taxpayer’s use of the property and including the taxable year, does not, during the first two-thirds of the useful life of the property, exceed the total of those allowances that would have been used had those allowances been computed under the method described in paragraph (2).",
    "Nothing in this subdivision shall be construed to limit or reduce an allowance otherwise allowable under subdivision (a).",
    "(c) Any grapevine replaced in a vineyard in California in a taxable year beginning on or after January 1, 1992, as a direct result of a phylloxera infestation in that vineyard, and any grapevine replaced in a vineyard in California in a taxable year beginning on or after January 1, 1997, as a direct result of Pierce’s disease in that vineyard, shall have a useful life of five years, except that it shall have a class life of 10 years for purposes of depreciation under Section 168(g)(2) of the Internal Revenue Code where the taxpayer has made an election under Section 263A(d)(3) of the Internal Revenue Code not to capitalize costs of the infested vineyard. Every taxpayer claiming a deduction under this section with respect to a grapevine as described in this subdivision shall obtain a written certification from an independent state-certified integrated pest management adviser, or a state agricultural commissioner or adviser, that specifies that the replanting was necessary to restore a vineyard infested with phylloxera or Pierce’s disease. The taxpayer shall retain the certification for future audit purposes.",
    "(d) For purposes of this part, the deduction for property leased to governments and other tax-exempt entities, as defined in Section 168(h) of the Internal Revenue Code, shall be limited to the amount determined under Section 168(g) of the Internal Revenue Code, relating to alternative depreciation system for certain property.",
    "(e) (1) In the case of any building erected or improvements made on leased property, if the building or improvement is property to which this section applies, the depreciation deduction shall be determined under the provisions of this section.",
    "(2) An improvement shall be treated for purposes of determining gain or loss under this part as disposed of by the lessor when so disposed of or abandoned if both of the following occur:",
    "(A) The improvement is made by the lessor of leased property for the lessee of that property.",
    "(B) The improvement is irrevocably disposed of or abandoned by the lessor at the termination of the lease by the lessee.",
    "This subdivision shall not apply to any property to which Section 168 of the Internal Revenue Code does not apply for federal purposes by reason of Section 168(f) of the Internal Revenue Code. Any election made under Section 168(f)(1) of the Internal Revenue Code for federal purposes with respect to that property shall be treated as a binding election for state purposes under this subdivision with respect to that same property and no separate election under subdivision (e) of Section 23051.5 with respect to that property shall be allowed.",
    "(3) (A) In determining a lease term, both of the following shall apply:",
    "(i) There shall be taken into account options to renew.",
    "(ii) Two or more successive leases which are part of the same transaction (or a series of related transactions) with respect to the same or substantially similar property shall be treated as one lease.",
    "(B) For purposes of clause (i) of subparagraph (A), in the case of nonresidential real property or residential rental property, there shall not be taken into account any option to renew at fair market value determined at the time of renewal.",
    "(f) (1) Section 167(g) of the Internal Revenue Code, relating to depreciation under income forecast method, shall apply except as otherwise provided.",
    "(2) Section 167(g)(2)(C) of the Internal Revenue Code is modified by substituting “Section 19521” in lieu of “Section 460(b)(7)” of the Internal Revenue Code.",
    "(3) Section 167(g)(5)(D) of the Internal Revenue Code is modified by substituting “Part 10.2 (commencing with Section 18401) (other than Article 2 (commencing with Section 19021) and Sections 19142 to 19150, inclusive)” in lieu of “Subtitle F (other than Sections 6654 and 6655).”",
    "(4) Section 167(g)(5)(E) of the Internal Revenue Code, relating to treatment of distribution costs, shall not apply.",
    "(5) Section 167(g)(7) of the Internal Revenue Code, relating to treatment of participations and residuals, shall not apply."]
  -- CA:24349.1@RTC24349.1.202523192
  | .tax24349z1 =>
    ["(a) Section 280F of the Internal Revenue Code, relating to limitations on depreciation for luxury automobiles and certain property used for personal purposes, shall apply, except as otherwise provided.",
    "(b) Except as provided in subdivision (c), Section 280F of the Internal Revenue Code shall be modified as follows:",
    "(1) The terms “deduction” or “recovery deduction,” relating to amounts allowable as a deduction under Section 168 of the Internal Revenue Code, mean the amount allowable as a deduction for depreciation under this part.",
    "(2) The term “recovery period,” relating to property under Section 168 of the Internal Revenue Code, means the class life asset depreciation range allowable under this part.",
    "(3) The provisions of Section 280F of the Internal Revenue Code which relate to the investment tax credit shall not be applicable for purposes of this part.",
    "(c) Paragraphs (1) and (2) of subdivision (b) shall not apply to Section 24356.7 property.",
    "(d) The amendments made by Section 13202(a) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 280F of the Internal Revenue Code, relating to limitation on depreciation for luxury automobiles; limitation where certain property used for personal purposes, shall not apply."]
  -- CA:24350@RTC24350.19591127
  | .tax24350 =>
    ["Paragraphs (2), (3), and (4) of Section 24349(b) shall apply only in the case of property (other than intangible property) described in Section 24349(a) with a useful life of three years or more—",
    "(a) The construction, reconstruction, or erection of which is completed after December 31, 1958, and then only to that portion of the basis which is properly attributable to such construction, reconstruction, or erection after December 31, 1958; or",
    "(b) Acquired after December 31, 1958, if the original use of such property commences with the taxpayer and commences after such date."]
  -- CA:24352.5@RTC24352.5.19711
  | .tax24352z5 =>
    ["(a) Under regulations prescribed by the Franchise Tax Board, a taxpayer may, for purposes of computing the allowance under Section 24349 with respect to personal property, reduce the amount taken into account as salvage value by an amount which does not exceed 10 percent of the basis of such property (as determined under Section 24353 as of the time as of which such salvage value is required to be determined).",
    "(b) For purposes of this section, the term “personal property” means depreciable personal property (other than livestock) with a useful life of three years or more."]
  -- CA:24353@RTC24353.19948618
  | .tax24353 =>
    ["(a) The basis on which exhaustion, wear and tear, and obsolescence are to be allowed in respect of any property shall be the adjusted basis provided in Section 24911 for the purpose of determining the gain on the sale or other disposition of the property.",
    "(b) If any property is acquired subject to a lease, each of the following shall apply:",
    "(1) No portion of the adjusted basis shall be allocated to the leasehold interest.",
    "(2) The entire adjusted basis shall be taken into account in determining the depreciation deduction, if any, with respect to the property subject to lease."]
  -- CA:24354.1@RTC24354.1.2000862135
  | .tax24354z1 =>
    ["(a) Except as provided in subdivisions (b) and (c) of this section, in the case of property of the type defined in Section 1250(c) of the Internal Revenue Code, subdivision (b) of Section 24349 shall not apply and the term “reasonable allowance” as used in subdivision (a) of Section 24349 shall include an allowance computed in accordance with regulations prescribed by the Franchise Tax Board, under any of the following methods:",
    "(1) The straight line method,",
    "(2) The declining balance method, using a rate not exceeding 150 percent of the rate which would have been used had the annual allowance been computed under the method described in paragraph (1), or",
    "(3) Any other consistent method productive of an annual allowance which, when added to all allowances for the period commencing with the taxpayer’s use of the property and including the taxable year, does not, during the first two-thirds of the useful life of the property, exceed the total of such allowances which would have been used had such allowances been computed under the method described in paragraph (2).",
    "Nothing in this subdivision shall be construed to limit or reduce an allowance otherwise allowable under subdivision (a) of Section 24349 except where allowable solely by reason of paragraph (2), (3), or (4) of subdivision (b) of Section 24349.",
    "(b) (1) Subdivision (a) of this section shall not apply, and subdivision (b) of Section 24349 shall apply in any taxable year, to a building or structure—",
    "(A) Which is residential rental property located within the United States or any of its possessions, or located within a foreign country if a method of depreciation for such property comparable to the method provided in paragraph (2) or (3) of subdivision (b) of Section 24349 is provided by the laws of such country and",
    "(B) The original use of which commences with the taxpayer. In the case of residential rental property located within a foreign country, the original use of which commences with the taxpayer, if the allowance for depreciation provided under the laws of such country for such property is greater than that provided under subdivision (a) of this section, but less than that provided under subdivision (b) of Section 24349, the allowance for depreciation under subdivision (b) of Section 24349 shall be limited to the amount provided under the laws of such country.",
    "(2) For purposes of paragraph (1), a building or structure shall be considered to be residential rental property for any taxable year only if 80 percent or more of the gross rental income from such building or structure for such year is rental income from dwelling units (within the meaning of paragraph (3) of subdivision (c) of Section 24354.2. For purposes of the preceding sentence, if any portion of such building or structure is occupied by the taxpayer, the gross rental income from such building or structure shall include the rental value of the portion so occupied.",
    "(3) Any change in the computation of the allowance for depreciation for any taxable year, permitted or required by reason of the application of paragraph (1), shall not be considered a change in a method of accounting.",
    "(c) Subdivision (a) of this section shall not apply, and subdivision (b) of Section 24349 shall apply, in the case of property—",
    "(1) The construction, reconstruction, or erection of which was begun before January 1, 1971, or",
    "(2) For which a written contract entered into before January 1, 1971, with respect to any part of the construction, reconstruction, or erection or for the permanent financing thereof, was on January 1, 1971, and at all times thereafter, binding on the taxpayer.",
    "(d) Except as provided in subdivision (e), in the case of property of the type defined in Section 1250(c) of the Internal Revenue Code acquired after December 31, 1970, the original use of which does not commence with the taxpayer, the allowance for depreciation under Sections 24349 to 24354.2, inclusive, shall be limited to an amount computed under—",
    "(1) The straight line method, or",
    "(2) Any other method determined by the Franchise Tax Board to result in a reasonable allowance under subdivision (a) of Section 24349, not including—",
    "(A) Any declining balance method,",
    "(B) The sum of the years-digits method, or",
    "(C) Any other method allowable solely by reason of the application of paragraph (4) of subdivision (b) of Section 24349 or paragraph (3) of subdivision (a) of this section.",
    "(e) In the case of property of the type defined in Section 1250(c) of the Internal Revenue Code which is residential rental property (as defined in paragraph (2) of subdivision (b)) acquired after December 31, 1970, having a useful life of 20 years or more, the original use of which does not commence with the taxpayer, the allowance for depreciation under Sections 24349 to 24354.2, inclusive, shall be limited to an amount computed under—",
    "(1) The straight line method,",
    "(2) The declining balance method, using a rate not exceeding 125 percent of the rate which would have been used had the annual allowance been computed under the method described in paragraph (1), or",
    "(3) Any other method determined by the Franchise Tax Board to result in a reasonable allowance under subdivision (a) of Section 24349, not including—",
    "(A) The sum of the years-digits method,",
    "(B) Any declining balance method using a rate in excess of the rate permitted under paragraph (2), or",
    "(C) Any other method allowable solely by reason of the application of paragraph (4) of subdivision (b) of Section 24349 or paragraph (3) of subdivision (a) of this section.",
    "(f) (1) For purposes of subdivisions (b), (d), and (e), if property of the type defined in Section 1250(c) of the Internal Revenue Code which is not property described in subdivision (a) of Section 24349 when its original use commences, becomes property described in subdivision (a) of Section 24349 after December 31, 1970, such property shall not be treated as property the original use of which commences with the taxpayer.",
    "(2) Subdivisions (d) and (e) shall not apply in the case of property of the type defined in Section 1250(c) of the Internal Revenue Code, acquired after December 31, 1970, pursuant to a written contract for the acquisition of such property or for the permanent financing thereof, which was, on December 31, 1970, and at all times thereafter, binding on the taxpayer.",
    "(g) This section shall not apply to public utility property which means property used predominantly in the trade or business of the furnishing or sale of—",
    "(1) Electrical energy, water, or sewage disposal services,",
    "(2) Gas or steam through a local distribution system,",
    "(3) Telephone services, or other communication services if furnished or sold by the Communications Satellite Corporation for purposes authorized by the Communications Satellite Act of 1962 (47 U.S.C. 701), or",
    "(4) Transportation of gas or steam by pipeline,",
    "if the rates for such furnishing or sale, as the case may be, have been established or approved by a state or political subdivision thereof, by any agency or instrumentality of the United States, or by a public service or public utility commission or other similar body of any state or political subdivision thereof."]
  -- CA:24356@RTC24356.202523193
  | .tax24356 =>
    ["(a) (1) In the case of Section 24356 property, the term “reasonable allowance” as used in subdivision (a) of Section 24349, may, at the election of the taxpayer, include an allowance, for the first taxable year for which a deduction is allowable under Sections 24349 through 24354 to the taxpayer with respect to such property, of 20 percent of the cost of that property.",
    "(2) If in any one taxable year the cost of Section 24349 property with respect to which the taxpayer may elect an allowance under paragraph (1) for that taxable year exceeds ten thousand dollars ($10,000), then paragraph (1) applies with respect to those items selected by the taxpayer, but only to the extent of an aggregate cost of ten thousand dollars ($10,000).",
    "(b) (1) In lieu of subdivision (a), Section 179 of the Internal Revenue Code, relating to election to expense certain depreciable business assets, applies, except as otherwise provided.",
    "(2) Section 179(b)(1) of the Internal Revenue Code, relating to dollar limitation, does not apply and in lieu thereof, the aggregate cost that may be taken into account under Section 179(a) of the Internal Revenue Code, for any taxable year, shall not exceed twenty-five thousand dollars ($25,000).",
    "(3) Section 179(b)(2) of the Internal Revenue Code, relating to reduction in limitation, does not apply and in lieu thereof, the limitation under paragraph (2), for any taxable year, shall be reduced, but not below zero, by the amount by which the cost of Section 179 property, as defined in Section 179(d)(1) of the Internal Revenue Code, except as otherwise provided, that is placed in service during the taxable year, exceeds two hundred thousand dollars ($200,000).",
    "(4) Section 179 of the Internal Revenue Code is modified to provide that the “aggregate amount disallowed” referred to in Section 179(b)(3)(B) of the Internal Revenue Code shall be computed under this part as that section read on the date the property generating the amount disallowed was placed in service.",
    "(5) Section 179(c)(2) of the Internal Revenue Code, relating to elections, shall not apply.",
    "(6) Section 179(d)(1)(A)(ii) of the Internal Revenue Code, relating to computer software, shall not apply.",
    "(7) Section 179(e) of the Internal Revenue Code, relating to special rules for qualified disaster assistance property, shall not apply.",
    "(c) (1) The election under this section for any taxable year shall be made within the time prescribed by law (including extensions thereof) for filing the return for such taxable year. The election shall be made in such manner as the Franchise Tax Board may by regulations prescribe.",
    "(2) Any election made under this section shall not be revoked except with the consent of the Franchise Tax Board.",
    "(d) (1) For purposes of this section, the term “Section 24356 property” means tangible personal property:",
    "(A) Of a character subject to the allowance for depreciation under Sections 24349 through 24354;",
    "(B) Acquired by purchase after December 31, 1958, for use in a trade or business, and",
    "(C) With a useful life (determined at the time of such acquisition) of six years or more.",
    "(2) For purposes of paragraph (1), the term “purchase” means any acquisition of property, but only if:",
    "(A) The property is not acquired from a person whose relationship to the person acquiring it would result in the disallowance of losses under Section 24427 (but, in applying Section 267 of the Internal Revenue Code, relating to losses, expenses, and interest with respect to transactions between related taxpayers, for purposes of this section, Section 267(c)(4) of the Internal Revenue Code shall be treated as providing that the family of an individual shall include only the individual’s spouse, ancestors, and lineal descendants);",
    "(B) The property is not acquired by one member of an affiliated group from another member of the same affiliated group, and",
    "(C) The basis of the property in the hands of the person acquiring it is not determined in whole or in part by reference to the adjusted basis of that property in the hands of the person from whom acquired.",
    "(3) For purposes of this section, the cost of property does not include so much of the basis of such property as is determined by reference to the basis of other property held at any time by the person acquiring that property.",
    "(4) For purposes of subdivision (a) and subdivision (b) of this section:",
    "(A) All members of an affiliated group shall be treated as one taxpayer, and",
    "(B) The Franchise Tax Board shall apportion the dollar limitation contained in subdivision (a) or subdivision (b) among the members of the affiliated group in the manner as it shall by regulations prescribe.",
    "(5) For purposes of paragraphs (2) and (4), the term “affiliated group” has the meaning assigned to it by Section 1504 of the Internal Revenue Code, except that, for those purposes, the phrase “more than 50 percent” shall be substituted for the phrase “at least 80 percent” each place it appears in Section 1504(a) of the Internal Revenue Code.",
    "(6) In applying Section 24353, the adjustment under paragraph (1) of subdivision (b) of Section 24916, resulting by reason of an election made under this section with respect to any Section 24356 property, shall be made before any other deduction allowed by subdivision (a) of Section 24349 is computed.",
    "(e) The Franchise Tax Board shall prescribe those regulations as may be necessary to carry out the purposes of this section."]
  -- CA:24356.1@RTC24356.1.202523194
  | .tax24356z1 =>
    ["(a) The amendments made by Section 124 of the Consolidated Appropriations Act, 2016 (Public Law 114-113) to Section 179 of the Internal Revenue Code, relating to elections to expense certain depreciable business assets, shall not apply.",
    "(b) The amendments made by Section 13101 of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 179 of the Internal Revenue Code, relating to elections to expense certain depreciable business assets, shall not apply."]
  -- CA:24357@RTC24357.202523195
  | .tax24357 =>
    ["(a) There shall be allowed as a deduction any charitable contribution, as defined in Section 24359, the payment of which is made within the taxable year. A charitable contribution shall be allowable as a deduction only if verified under regulations prescribed by the Franchise Tax Board.",
    "(b) (1) In the case of a corporation reporting its income on the accrual basis, the corporation may elect to treat the contribution as paid during that taxable year if both of the following occur:",
    "(A) The board of directors authorizes a charitable contribution during the taxable year.",
    "(B) Payment of the contribution is made after the close of that taxable year and on or before the 15th day of the fourth month following the close of the taxable year.",
    "(2) The election allowed by paragraph (1) may be made only at the time of the filing of the return for the taxable year, and shall be signified in the manner as the Franchise Tax Board shall by regulations prescribe.",
    "(c) For purposes of this section, payment of a charitable contribution that consists of a future interest in tangible personal property shall be treated as made only when all intervening interests in, and rights to the actual possession or enjoyment of, the property have expired or are held by persons other than the taxpayer or those standing in a relationship to the taxpayer described in Section 24428. For purposes of the preceding sentence, a fixture which is intended to be severed from the real property shall be treated as tangible personal property.",
    "(d) No deduction shall be allowed under this section for traveling expenses (including amounts expended for meals and lodging) while away from home, whether paid directly or by reimbursement, unless there is no significant element of personal pleasure, recreation, or vacation in that travel.",
    "(e) (1) Section 170(f)(8) of the Internal Revenue Code, relating to substantiation requirement for certain contributions, shall apply, except as otherwise provided.",
    "(2) No deduction shall be denied under Section 170(f)(8) of the Internal Revenue Code, relating to substantiation requirement for certain contributions, upon a showing that the requirements in Section 170(f)(8) of the Internal Revenue Code have been met with respect to that contribution for federal purposes.",
    "(f) Section 170(f)(9) of the Internal Revenue Code, relating to denial of deduction where contribution for lobbying activities, shall apply, except as otherwise provided.",
    "(g) (1) Notwithstanding any other provision of law to the contrary, for purposes of this section and Section 24341, Section 170 of the Internal Revenue Code, relating to charitable, etc., contributions and gifts, shall be applied to allow a taxpayer to elect to treat any contribution described in paragraph (2) made in January 2005, as if that contribution was made on December 31, 2004, and not in January 2005.",
    "(2) A contribution is described in this paragraph if that contribution is a cash contribution made for the relief of victims in areas affected by the December 26, 2004, Indian Ocean tsunami for which a charitable contribution deduction is allowable under this section.",
    "(h) (1) Section 170(f)(11)(E) of the Internal Revenue Code, relating to qualified appraisal and appraiser, shall apply, except as otherwise provided.",
    "(2) This subdivision shall apply to appraisals prepared with respect to returns or submissions filed on or after January 1, 2010.",
    "(i) (1) Section 170(f)(16) of the Internal Revenue Code, relating to contributions of clothing and household items, shall apply, except as otherwise provided.",
    "(2) This subdivision shall apply to contributions made on or after January 1, 2010.",
    "(j) (1) Section 170(f)(17) of the Internal Revenue Code, relating to recordkeeping, shall apply, except as otherwise provided.",
    "(2) This subdivision shall apply to contributions made on or after January 1, 2010.",
    "(k) (1) Section 170(o) of the Internal Revenue Code, relating to special rules for fractional gifts, shall apply, except as otherwise provided.",
    "(2) This subdivision shall apply to contributions made on or after January 1, 2010.",
    "(l) (1) (A) The amendments made by Section 605(a)(1) of Public Law 117-328 adding paragraph (7) to Section 170(h) of the Internal Revenue Code, relating to limitation on deduction for qualified conservation contributions made by passthrough entities, shall apply, except as otherwise provided.",
    "(B) Section 170(h)(7)(G) of the Internal Revenue Code, relating to regulations, as added by Section 605(a)(1) of Public Law 117-328, shall not apply.",
    "(C) Section 605(a)(3) of Public Law 117-328, relating to extension of statute of limitations for listed transactions, shall apply and is modified by substituting “Section 19755” for “sections 6501(c)(10) and 6235(c)(6) of such Code.”",
    "(2) The amendments made by Section 605(b) of Public Law 117-328 adding paragraph (19) to Section 170(f) of the Internal Revenue Code, relating to certain qualified conservation contributions, shall apply.",
    "(3) This subdivision shall apply to contributions made on or after January 1, 2024.",
    "(m) Section 605(d)(2) of Public Law 117-328, relating to opportunity to correct, shall apply."]
  -- CA:24357.1@RTC24357.1.20101471
  | .tax24357z1 =>
    ["(a) The amount of any charitable contribution of property otherwise taken into account under Section 24357 shall be reduced by the amount of gain that would have been realized if the property contributed had been sold by the taxpayer at its fair market value (determined at the time of that contribution).",
    "(b) For purposes of subdivision (a), in the case of a charitable contribution of less than the taxpayer’s entire interest in the property contributed, the taxpayer’s adjusted basis in that property shall be allocated between the interest contributed and any interest not contributed in accordance with regulations prescribed by the Franchise Tax Board.",
    "(c) The provisions of subdivision (a) shall apply in the case of a charitable contribution of tangible personal property if either of the following conditions is satisfied:",
    "(1) The use by the donee is unrelated to the purpose or function constituting the basis for its exemption under Section 501 of the Internal Revenue Code or Section 23701, or, in the case of a governmental unit, to any purpose or function described in Section 24359.",
    "(2) The tangible personal property is applicable property that is sold, exchanged, or otherwise disposed of by the donee before the last day of the taxable year in which the contribution was made and with respect to which the donee has not made a certification in accordance with paragraph (3) of subdivision (d).",
    "(d) (1) In the case of an applicable disposition of applicable property, there shall be included in the income of the donor of that property for the taxable year of the donor in which the applicable disposition occurs an amount equal to the excess, if any, of the following amount:",
    "(A) The amount of the deduction allowed to the donor under Section 24357 with respect to that property, over",
    "(B) The donor’s basis in that property at the time that property was contributed.",
    "(2) For purposes of this section:",
    "(A) “Applicable disposition” means any sale, exchange, or other disposition by the donee of applicable property after the last day of the taxable year of the donor in which that property was contributed, and before the last day of the three-year period beginning on the date of the contribution of that property, unless the donee makes a certification in accordance with paragraph (3).",
    "(B) “Applicable property” means charitable deduction property, as defined in Section 6050L(a)(2)(A) of the Internal Revenue Code, that is tangible personal property, the use of which is identified by the donee as related to the purpose or function constituting the basis of the donee’s exemption under Section 501 of the Internal Revenue Code or Section 23701, and for which a deduction in excess of the donor’s basis is allowed.",
    "(3) A certification meets the requirements of this paragraph if it is a written statement, which is signed under penalty of perjury by an officer of the donee organization, that meets either of the following conditions:",
    "(A) Certifies that the use of the property by the donee was related to the purpose or function constituting the basis for the donee’s exemption under Section 501 of the Internal Revenue Code or Section 23701 and describes how the property was used and how that use furthered that purpose or function.",
    "(B) States the intended use of the property by the donee at the time of the contribution and certifies that the intended use has become impossible or infeasible to implement.",
    "(e) (1) For purposes of Section 24357 and subdivision (a), and notwithstanding Section 24912, in the case of a charitable contribution of taxidermy property that is made by the person who prepared, stuffed, or mounted the property, or by any person who paid or incurred the cost of such preparation, stuffing, or mounting, only the cost of the preparing, stuffing, or mounting shall be included in the basis of that property.",
    "(2) For purposes of this section, “taxidermy property” means any work of art that satisfies all of the following requirements:",
    "(A) Is the reproduction or preservation of an animal, in whole or in part.",
    "(B) Is prepared, stuffed, or mounted for purposes of recreating one or more characteristics of the animal.",
    "(C) Contains a part of the body of the dead animal.",
    "(f) The amendments made to this section by the act adding this subdivision shall apply to contributions made on or after January 1, 2010, without regard to taxable year."]
  -- CA:24357.2@RTC24357.2.2000862143
  | .tax24357z2 =>
    ["(a) In the case of a contribution (not made by a transfer in trust) of an interest in property which consists of less than the taxpayer’s entire interest in such property, a deduction shall be allowed under Section 24357 only to the extent that the value of the interest contributed would be allowable as a deduction under Section 24357 if such interest had been transferred in trust. For purposes of this subdivision, a contribution by a taxpayer of the right to use property shall be treated as a contribution of less than the taxpayer’s entire interest in such property.",
    "(b) Subdivision (a) shall not apply to a contribution of—",
    "(1) A remainder interest in a personal residence or farm,",
    "(2) An undivided portion of the taxpayer’s entire interest in property,",
    "(3) A qualified conservation contribution (as defined in Section 24357.7).",
    "(c) The amendments made to this section by the 1977–78 Legislature shall apply with respect to contributions of transfers made after December 31, 1976, and before June 14, 1977.",
    "(d) The amendments made to this section by the 1981–82 Regular Session of the Legislature shall apply with respect to contributions or transfers made in taxable years beginning on and after January 1, 1982."]
  -- CA:24357.4@RTC24357.4.19711
  | .tax24357z4 =>
    ["If, in connection with any charitable contribution, a liability is assumed by the recipient or by any other person, or if a charitable contribution is of property which is subject to a liability, then, to the extent necessary to avoid the duplication of amounts, the amount taken into account for purposes of Section 24357 as the amount of the charitable contribution—",
    "(a) Shall be reduced for interest (1) which has been paid (or is to be paid) by the taxpayer, (2) which is attributable to the liability, and (3) which is attributable to any period after the making of the contribution, and",
    "(b) In the case of a bond, shall be further reduced for interest (1) which has been paid (or is to be paid) by the taxpayer on indebtedness incurred or continued to purchase or carry such bond, and (2) which is attributable to any period before the making of the contribution.",
    "The reduction pursuant to subdivision (b) shall not exceed the interest (including interest equivalent) on the bond which is attributable to any period before the making of the contribution and which is not (under the taxpayer’s method of accounting) includable in the gross income of the taxpayer for any taxable year. For purposes of this section, the term “bond” means any bond, debenture, note, or certificate or other evidence of indebtedness."]
  -- CA:24357.7@RTC24357.7.20101472
  | .tax24357z7 =>
    ["(a) (1) For purposes of paragraph (3) of subdivision (b) of Section 24357.2, the term “qualified conservation contribution” means a contribution—",
    "(A) Of a qualified real property interest,",
    "(B) To a qualified organization,",
    "(C) Exclusively for conservation purposes.",
    "(2) For purposes of this subdivision, the term “qualified real property interest” means any of the following interests in real property:",
    "(i) The entire interest of the donor other than a qualified mineral interest.",
    "(ii) A remainder interest.",
    "(iii) A restriction (granted in perpetuity) on the use which may be made of the real property.",
    "(b) For purposes of subdivision (a), the term “qualified organization” means an organization which:",
    "(1) Is described in subdivision (a) or (b) of Section 24359, or",
    "(2) Is described in Section 23701(d), and—",
    "(A) Meets the requirements of Section 509(a)(2) of the Internal Revenue Code, or",
    "(B) Meets the requirements of Section 509(a)(3) of the Internal Revenue Code and is controlled by an organization described in paragraph (1) or in subparagraph (A).",
    "(c) For purposes of this section, the term “conservation purpose” means any of the following:",
    "(1) The preservation of land areas for outdoor recreation by, or the education of, the general public.",
    "(2) The protection of a relatively natural habitat of fish, wildlife, or plants, or similar ecosystem.",
    "(3) The preservation of open space (including farm land and forest land) where that preservation is for any of the following:",
    "(A) For the scenic enjoyment of the general public.",
    "(B) Pursuant to a clearly delineated federal, state, or local governmental conservation policy, and will yield a significant public benefit.",
    "(C) The preservation of a historically important land area or a certified historic structure.",
    "(d) In the case of any contribution of a qualified real property interest, which is a restriction with respect to the exterior of a building described in paragraph (2) of subdivision (e), that contribution shall not be considered to be exclusively for conservation purposes unless all of the following conditions are met:",
    "(1) That interest includes a restriction that preserves the entire exterior of the building, including the front, sides, rear, and height of the building, and prohibits any change in the exterior of the building that is inconsistent with the historical character of that exterior.",
    "(2) The donor and donee enter into a written agreement certifying, under penalty of perjury, that the donee is a qualified organization, as defined in subdivision (b), with a purpose of environmental protection, land conservation, and open-space preservation, and has the resources to manage and enforce the restriction and a commitment to do so.",
    "(3) In the case of any contribution made in a taxable year beginning on or after January 1, 2010, the taxpayer includes with the taxpayer’s return for the taxable year of the contribution all of the following information:",
    "(A) A qualified appraisal, within the meaning of Section 170(f)(11)(E) of the Internal Revenue Code, of the qualified property interest.",
    "(B) Photographs of the entire exterior of the building.",
    "(C) A description of all restrictions on the development of the building.",
    "(e) The term “certified historic structure” means either of the following:",
    "(1) Any building, structure, or land area that is listed in the National Register.",
    "(2) (A) Any building that is located in a registered historic district (as defined in Section 47(c)(3)(B) of the Internal Revenue Code) and is certified by the Secretary of the Interior to the secretary as being of historic significance to the district.",
    "(B) A building, structure, or land area satisfies the requirements of subparagraph (A) if it satisfies those requirements either at the time of the transfer or on the due date (including extensions) for filing the transferor’s return under this part for the taxable year in which the transfer is made.",
    "(f) For purposes of this section:",
    "(1) A contribution shall not be treated as exclusively for conservation purposes unless the conservation purpose is protected in perpetuity.",
    "(2) (A) Except as provided in subparagraph (B), in the case of a contribution of any interest where there is a retention of a qualified mineral interest, this subdivision shall not be treated as met if at any time there may be extraction or removal of minerals by any surface mining method.",
    "(B) With respect to any contribution of property in which the ownership of the surface estate and mineral interests has been and remains separated, paragraph (1) shall be treated as met if the probability of surface mining occurring on that property is so remote as to be negligible.",
    "(g) For purposes of this section, the term “qualified mineral interest” means either of the following:",
    "(1) Subsurface oil, gas, or other minerals.",
    "(2) The right to access to those minerals.",
    "(h) The amendments made to this section by the act adding this subdivision shall apply to contributions made on or after January 1, 2010."]
  -- CA:24357.8@RTC24357.8.199832282
  | .tax24357z8 =>
    ["(a) In the case of a qualified research contribution, the amount otherwise allowed as a deduction under Section 24357, shall be reduced by that amount of the reduction provided by Section 24357.1 which is no greater than the sum of the following:",
    "(1) One-half of the amount computed pursuant to Section 24357.1 (computed without regard to this paragraph).",
    "(2) The amount (if any) by which the charitable contribution deduction under this section for any qualified research contribution (computed by taking into account the amount determined by paragraph (1), but without regard to this paragraph) exceeds twice the basis of the property.",
    "(b) For purposes of this section, “qualified research contribution” means a charitable contribution by a taxpayer of tangible personal property described in paragraph (1) of Section 1221 of the Internal Revenue Code, but only if all of the following conditions are met:",
    "(1) The contribution is to an educational organization which is described in subsection (b)(1)(A)(ii) of Section 170 of the Internal Revenue Code and which is an institution of higher education (as defined in Section 3304(f) of the Internal Revenue Code of 1954) in California.",
    "(2) The contribution is made not later than two years after the date the construction of the property is substantially completed.",
    "(3) The original use of the property is by the donee.",
    "(4) The property is scientific equipment or apparatus substantially all of the use of which by the donee is for research or experimentation (within the meaning of Section 24365), or for research training, in physical, applied, or biological sciences, or for instructional purposes.",
    "(5) The property is not transferred by the donee in exchange for money, other property, or services.",
    "(6) The taxpayer receives from the donee a written statement representing that its use and disposition of the property will be in accordance with this section, and with respect to property substantially all of the use of which is for instructional purposes, the taxpayer receives from the donee a written statement representing that the property will be used as an integral part of the instructional program. In the case of a computer, the statement shall also represent that the donee has acquired or will acquire, necessary basic operational software and the means to provide trained staff to utilize the property.",
    "(7) The contribution is made on or after July 1, 1983, and on or before December 31, 1993.",
    "(8) The taxpayer shall report to the Franchise Tax Board, on forms prescribed by the board, the name and address of the recipient educational organization, a description of the qualified charitable contribution, the fair market value of the contribution, and the date the contribution was made. The taxpayer shall forward a copy of the forms, along with the written statements prescribed in paragraph (6), to the following:",
    "(A) The President of the University of California, in the case of contributions to institutions within the University of California system.",
    "(B) California Postsecondary Education Commission, in the case of contributions to private institutions.",
    "(C) The Chancellor of the California State University, in the case of contributions to institutions within the California State University system.",
    "(D) The Chancellor of the California Community Colleges, in the case of contributions to institutions within the California Community College system.",
    "(c) For purposes of this section, the term “taxpayer” shall not include a service organization (as defined in Section 414(m)(3) of the Internal Revenue Code )."]
  -- CA:24357.9@RTC24357.9.20023550
  | .tax24357z9 =>
    ["(a) In the case of a qualified computer contribution, the amount otherwise allowed as a deduction under Section 24357 shall be reduced by that amount of the reduction provided by Section 24357.1 that is no greater than the sum of the following:",
    "(1) One-half of the amount computed pursuant to Section 24357.1 (computed without regard to this paragraph).",
    "(2) The amount (if any) by which the charitable contribution deduction under this section for any qualified computer contribution (computed by taking into account the amount determined by paragraph (1), but without regard to this paragraph) exceeds twice the basis of the property.",
    "(b) For purposes of this section, the term “qualified computer contribution” means a charitable contribution by a corporation of any computer technology or equipment, but only if all of the following apply:",
    "(1) The contribution is to either of the following:",
    "(A) An educational organization described in Section 170(b)(1)(A)(ii) of the Internal Revenue Code.",
    "(B) An entity described in Section 23701d and exempt from tax under Section 23701 (other than an entity described in subparagraph (A)) that is organized primarily for purposes of supporting elementary and secondary education in California.",
    "(C) A public library (as described in Section 170(e)(6)(B)(i)(III) of the Internal Revenue Code).",
    "(2) The contribution is made not later than three years after the date the taxpayer acquired the property (or in the case of property constructed by the taxpayer, the date the construction of the property is substantially completed).",
    "(3) The original use of the property is by the donor or the donee.",
    "(4) Substantially all of the use of the property by the donee is for use within California for educational purposes in any of the grades K through 12 that are related to the purpose or function of the organization or entity.",
    "(5) The property is not transferred by the donee in exchange for money, other property, or services, except for shipping, installation, and transfer of costs.",
    "(6) The property will fit productively into the entity’s educational plan.",
    "(7) The entity’s use and disposition of the property will be in accordance with paragraphs (4) and (5).",
    "(8) The property meets the standards, if any, as the Secretary of the Treasury may have prescribed by regulation under Section 170(e)(6) of the Internal Revenue Code to assure that the property meets minimum functionality and suitability standards for educational purposes.",
    "(c) A contribution by a corporation of any computer technology or equipment to a private foundation (as defined in Section 509 of the Internal Revenue Code) shall be treated as a qualified computer contribution for purposes of this section if both of the following apply:",
    "(1) The contribution to the private foundation satisfies the requirements of paragraphs (2) and (5) of subdivision (b).",
    "(2) Within 30 days after that contribution, the private foundation does both of the following:",
    "(A) Contributes the property to an entity described in paragraph (1) of subdivision (b) that satisfies the requirements of paragraphs (4) to (7), inclusive, of subdivision (b).",
    "(B) Notifies the donor of that contribution.",
    "(d) In the case of property that is reacquired by the person who constructed the property, both of the following shall apply:",
    "(1) Paragraph (2) of subdivision (b) shall be applied to a contribution of that property by that person by taking into account the date that the original construction of the property was substantially completed.",
    "(2) Paragraph (3) of subdivision (b) shall not apply to that contribution.",
    "(e) For purposes of this section, property shall be treated as constructed by the taxpayer only if the cost of the parts used in the construction of that property (other than parts manufactured by the taxpayer or a related person) do not exceed 50 percent of the taxpayer’s basis in that property.",
    "(f) For purposes of this section:",
    "(1) “Computer technology or equipment” means computer software (as defined by Section 197(e)(3)(B) of the Internal Revenue Code), computer or peripheral equipment (as defined by Section 168(i)(2)(B) of the Internal Revenue Code), and fiber-optic cable related to computer use.",
    "(2) “Corporation” shall not include any of the following:",
    "(A) An “S corporation.”",
    "(B) A personal holding company (as defined in Section 542 of the Internal Revenue Code).",
    "(C) A service organization (as defined in Section 414(m)(3) of the Internal Revenue Code).",
    "(g) (1) This section shall not apply to any contribution made during any taxable year beginning on or after January 1, 2000, and before December 31, 2001.",
    "(2) This section shall not apply to any contributions made during any taxable year beginning after December 31, 2003."]
  -- CA:24357.10@RTC24357.10.19891352102
  | .tax24357z10 =>
    ["(a) For purposes of Section 24357, 80 percent of any amount described in subdivision (b) shall be treated as a charitable contribution.",
    "(b) For purposes of subdivision (a), an amount is described in this subdivision if each of the following applies:",
    "(1) The amount is paid by the taxpayer to or for the benefit of an educational organization which is:",
    "(A) Described in Section 170 (b)(1)(A)(ii) of the Internal Revenue Code.",
    "(B) An institution of higher education as defined in Section 3304(f) of the Internal Revenue Code.",
    "(2) The amount would be allowable as a deduction under this section but for the fact that the taxpayer receives (directly or indirectly) as a result of paying the amount the right to purchase tickets for seating at an athletic event in an athletic stadium of the institution.",
    "(c) If any portion of a payment is for the purchase of the tickets, the portion and the remaining portion (if any) of the payment shall be treated as separate amounts for purposes of this section."]
  -- CA:24358@RTC24358.202523196
  | .tax24358 =>
    ["(a) In the case of a corporation, the total deductions under Section 24357 for any taxable year, other than for contributions to which subdivision (b) applies, shall not exceed 10 percent of the taxpayer’s net income computed without regard to any of the following:",
    "(1) Subdivision (e) of Section 23802.",
    "(2) Sections 24357 to 24359, inclusive.",
    "(3) Article 2 (commencing with Section 24401) of Chapter 7 (except Sections 24407 to 24409, inclusive).",
    "(b) (1) Section 170(b)(2)(B) of the Internal Revenue Code, relating to qualified conservation contributions by certain corporate farmers and ranchers, shall apply, except as otherwise provided.",
    "(2) The phrase “made on or after January 1, 2010,” shall be substituted for “made after the date of the enactment of this subparagraph” in Section 170(b)(2)(B)(i)(II) of the Internal Revenue Code.",
    "(3) Section 170(b)(2)(B)(iii) of the Internal Revenue Code, as it read on January 1, 2015, shall apply.",
    "(c) Section 170(b)(2)(C) of the Internal Revenue Code, relating to qualified conservation contributions by certain Native Corporations, shall not apply, except as otherwise provided.",
    "(d) Section 170(d)(2) of the Internal Revenue Code, relating to corporations, shall apply with respect to excess contributions made during taxable years beginning on or after January 1, 1996."]
  -- CA:24359@RTC24359.199760589
  | .tax24359 =>
    ["For purposes of Sections 24357 to 24359, inclusive, the term “charitable contribution” means a contribution or gift to or for the use of—",
    "(a) A state, a possession of the United States, or any political subdivision of any of the foregoing, or the United States or the District of Columbia, but only if the contribution or gift is made for exclusively public purposes.",
    "(b) A corporation, trust, or community chest, fund, or foundation—",
    "(1) Created or organized in the United States or in any possession thereof, or under the law of the United States, any state, the District of Columbia, or any possession of the United States;",
    "(2) Organized and operated exclusively for religious, charitable, scientific, literary, or educational purposes or to foster national or international amateur sports competition (but only if no part of its activities involve the provision of athletic facilities or equipment), or for the prevention of cruelty to children or animals;",
    "(3) No part of the net earnings of which inures to the benefit of any private shareholder or individual; and",
    "(4) Which is not disqualified for tax exemption under Section 23701d by reason of attempting to influence legislation, and which does not participate in, or intervene in (including the publishing or distributing of statements), any political campaign on behalf of (or in opposition to) any candidate for public office.",
    "A contribution or gift by a corporation to a trust, chest, fund, or foundation shall be deductible by reason of this section only if it is to be used within the United States or any of its possessions exclusively for purposes specified in paragraph (2). Rules similar to the rules of subdivision (b) of Section 23701d shall apply for purposes of this section.",
    "(c) A post or organization of war veterans, or an auxiliary unit or society of, or trust or foundation for, any post or organization of war veterans—",
    "(1) Organized in the United States or any of its possessions, and",
    "(2) No part of the net earnings of which inures to the benefit of any private shareholder or individual.",
    "(d) A cemetery company owned and operated exclusively for the benefit of its members, or any corporation chartered solely for burial purposes as a cemetery corporation and not permitted by its charter to engage in any business not necessarily incident to that purpose, if the company or corporation is not operated for profit and no part of the net earnings of the company or corporation inures to the benefit of any private shareholder or individual."]
  -- CA:24359.1@RTC24359.1.199147229
  | .tax24359z1 =>
    ["Notwithstanding any other provision of law, any credit or deduction allowed by Section 23606 or 24357.8 shall not be disallowed on the basis that the contribution is made for the primary or incidental purpose of benefiting the donor in any of the following ways:",
    "(a) Encouraging institutions to interest and train students to use a computer, scientific equipment, or apparatus, thereby enlarging the future potential market by developing prospective purchases.",
    "(b) Developing and maintaining a favorable public image."]
  -- CA:24360@RTC24360.2000862147
  | .tax24360 =>
    ["In the case of any bond, as defined in Section 24363, the following rules shall apply to the amortizable bond premium (determined under Section 24361 on the bond):",
    "(a) In the case of a bond, the amount of the amortizable bond premium for the taxable year shall be allowed as a deduction.",
    "(b) In the case of any bond the interest on which is excludable from gross income under Chapter 3 (commencing with Section 23501), no deduction shall be allowed for the amortizable bond premium for the taxable year."]
  -- CA:24361@RTC24361.2000862148
  | .tax24361 =>
    ["(a) For purposes of subsection (b), the amount of bond premium, in the case of the holder of any bond, shall be determined—",
    "(1) With reference to the amount of the basis (for determining loss on sale or exchange) of such bond;",
    "(2) With reference to the amount payable on maturity or on earlier call date; and",
    "(3) With adjustments proper to reflect unamortized bond premium, with respect to the bond, for the period before the date as of which Section 24360 becomes applicable with respect to the taxpayer with respect to such bond.",
    "In no case shall the amount of bond premium on a convertible bond include any amount attributable to the conversion features of the bond.",
    "(b) The amortizable bond premium of the taxable year shall be the amount of the bond premium attributable to such year. In the case of a bond described in Section 24362(a) issued after January 22, 1951, and acquired after January 22, 1954, which has a call date not more than three years after the date of such issue, the amount of bond premium attributable to the taxable year in which the bond is called shall include an amount equal to the excess of the amount of the adjusted basis (for determining loss on sale or exchange) of such bond as of the beginning of the taxable year over the amount received on redemption of the bond or (if greater) the amount payable on maturity.",
    "(c) (1) Except as provided in regulations, the determinations required under subdivisions (a) and (b) shall be made on the basis of the taxpayer’s yield to maturity determined by—",
    "(A) Using the taxpayer’s basis for purposes of determining loss on sale or exchange of the obligation, and",
    "(B) Compounding at the close of each accrual period (as defined in Section 1272(a)(5) of the Internal Revenue Code).",
    "(2) For purposes of paragraph (1), if the amount payable on an earlier call date is used under subparagraph (B) of paragraph (1) in determining the amortizable bond premium attributable to the period before the earlier call date, that bond shall be treated as maturing on that date for the amount so payable and then reissued on that date for the amount so payable."]
  -- CA:24362@RTC24362.2000862149
  | .tax24362 =>
    ["(a) Sections 24360 to 24363.5, inclusive, shall apply to the bonds only if the taxpayer has elected to have these sections apply; in the case of any taxpayer, bonds the interest on which is not excludable from gross income.",
    "(b) The election authorized under this section shall be made in accordance with such regulations as the Franchise Tax Board shall prescribe. If such election is made with respect to any bond (described in subsection (a)) of the taxpayer, it shall also apply to all such bonds held by the taxpayer at the beginning of the first taxable year to which the election applies and to all such bonds thereafter acquired by him and shall be binding for all subsequent taxable years with respect to all such bonds of the taxpayer, unless, on application by the taxpayer, the Franchise Tax Board permits him, subject to such conditions as the Franchise Tax Board deems necessary, to revoke such election."]
  -- CA:24363.5@RTC24363.5.19891352107
  | .tax24363z5 =>
    ["(a) Except as provided in regulations, in the case of any taxable bond each of the following shall apply:",
    "(1) The amount of any bond premium shall be allocated among the interest payments on the bond under rules similar to the rules of subdivision (c) of Section 24361.",
    "(2) In lieu of any deduction under Section 24360, the amount of any premium so allocated to any interest payment shall be applied against (and operate to reduce) the amount of the interest payment.",
    "(b) For purposes of this section, the term “taxable bond” means any bond the interest of which is not excludable from gross income."]
  -- CA:24365@RTC24365.202523197
  | .tax24365 =>
    ["(a) Section 174 of the Internal Revenue Code, relating to research and experimental expenditures, shall apply, except as otherwise provided.",
    "(b) Section 174(b) of the Internal Revenue Code is modified to refer to subdivision (a) of Section 24916 in lieu of Section 1016(a)(1) of the Internal Revenue Code.",
    "(c) Section 174(c) of the Internal Revenue Code is modified to refer to Sections 24349 to 24356, inclusive, in lieu of Section 167 of the Internal Revenue Code.",
    "(d) The amendments made by Section 13206(a) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97), relating to amortization of research and experimental expenditures, for taxable years beginning on or after January 1, 2022, shall not apply."]
  -- CA:24368.1@RTC24368.1.199111771
  | .tax24368z1 =>
    ["(a) Section 167(e) of the Internal Revenue Code, relating to certain term interests not depreciable, shall apply.",
    "(b) The provisions of Section 7622(b) of Public Law 101-239, relating to the effective date of changes in treatment of transfers of franchises, trademarks, and trade names, shall apply.",
    "(c) The provisions of Section 7645(b) of Public Law 101-239, relating to the effective date of disallowance of depreciation for certain term interests, shall apply."]
  -- CA:17279.4@RTC17279.4.200569133
  | .tax17279z4 =>
    ["Section 198 of the Internal Revenue Code, relating to expensing of environmental remediation costs, is modified as follows:",
    "(a) For expenditures paid or incurred before January 1, 2004, all of the following shall apply:",
    "(1) If a taxpayer has, at any time, made an election for federal purposes under Section 198(a) of the Internal Revenue Code to have Section 198 of the Internal Revenue Code apply to a qualified environmental remediation expenditure, Section 198 of the Internal Revenue Code shall apply to that qualified environmental remediation expenditure for state purposes, a separate election for state purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 17024.5, and the federal election shall be binding for purposes of this part.",
    "(2) If a taxpayer fails to make an election for federal purposes under Section 198(a) of the Internal Revenue Code to have Section 198 of the Internal Revenue Code apply to a qualified environmental remediation expenditure, an election under Section 198(a) of the Internal Revenue Code shall not be allowed for state purposes, Section 198 of the Internal Revenue Code shall not apply to that qualified environmental remediation expenditure for state purposes, and a separate election for state purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 17024.5.",
    "(b) No inference as to the proper treatment for purposes of this part of qualified environmental remediation expenditures paid or incurred in taxable years beginning before January 1, 1998, shall be made.",
    "(c) Section 198(h) of the Internal Revenue Code, relating to termination, shall not apply.",
    "(d) Section 198 of the Internal Revenue Code, relating to expensing of environmental remediation costs, shall not apply to expenditures paid or incurred after December 31, 2003."]
  -- CA:24369.4@RTC24369.4.200569164
  | .tax24369z4 =>
    ["(a) Section 198 of the Internal Revenue Code, relating to expensing of environmental remediation costs, shall apply, except as otherwise provided.",
    "(b) Section 198(b)(2) is modified to refer to Sections 24349 to 24355, inclusive, in lieu of Section 167 of the Internal Revenue Code.",
    "(c) Section 198(f) is modified to refer to Section 24442 in lieu of Section 280B of the Internal Revenue Code.",
    "(d) For expenditures paid or incurred before January 1, 2004, each of the following shall apply:",
    "(1) If a taxpayer has, at any time, made an election for federal purposes under Section 198(a) of the Internal Revenue Code to have Section 198 of the Internal Revenue Code apply to a qualified environmental remediation expenditure, Section 198 of the Internal Revenue Code shall apply to that qualified environmental remediation expenditure for state purposes, a separate election for state purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 23051.5, and the federal election shall be binding for purposes of this part.",
    "(2) If a taxpayer fails to make an election for federal purposes under Section 198(a) of the Internal Revenue Code to have Section 198 of the Internal Revenue Code apply to a qualified environmental remediation expenditure, an election under Section 198(a) of the Internal Revenue Code shall not be allowed for state purposes, Section 198 of the Internal Revenue Code shall not apply to that qualified environmental remediation expenditure for state purposes, and a separate election for state purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 23051.5.",
    "(e) No inference as to the proper treatment for purposes of this part of qualified environmental remediation expenditures for periods before the enactment of this section shall be made.",
    "(f) Section 198(h) of the Internal Revenue Code, relating to termination, shall not apply.",
    "(g) Section 198 of the Internal Revenue Code, relating to expensing of environmental remediation costs, shall not apply to expenditures paid or incurred after December 31, 2003."]
  -- CA:24372.3@RTC24372.3.199387751
  | .tax24372z3 =>
    ["(a) Section 169 of the Internal Revenue Code, relating to amortization of pollution control facilities, shall apply, except as otherwise provided.",
    "(b) The deduction allowed by this section shall be available only with respect to facilities located in this state.",
    "(c) The “state certifying authority,” as defined in Section 169(d)(2) of the Internal Revenue Code, means the State Air Resources Board, in the case of air pollution, and the State Water Resources Control Board, in the case of water pollution."]
  -- CA:24372.5@RTC24372.5.199761188
  | .tax24372z5 =>
    ["(a) Section 194 of the Internal Revenue Code, relating to amortization of reforestation expenditures, shall apply, except as otherwise provided.",
    "(b) The deduction allowed by this section shall be available only with respect to qualified timber property located in this state."]
  -- CA:24377@RTC24377.2000862152
  | .tax24377 =>
    ["(a) A taxpayer engaged in the business of farming may elect to treat as expenses which are not chargeable to capital account expenditures (otherwise chargeable to capital account) which are paid or incurred by it during the taxable year for the purchase or acquisition of fertilizer, lime, ground limestone, marl, or other materials to enrich, neutralize, or condition land used in farming, or for the application of such materials to such land. The expenditures so treated shall be allowed as a deduction.",
    "(b) For purposes of subdivision (a), the term “land used in farming” means land used (before or simultaneously with the expenditures described in subdivision (a)) by the taxpayer or its tenant for the production of crops, fruits, or other agricultural products or for the sustenance of livestock.",
    "(c) The election under subdivision (a) for any taxable year shall be made within the time prescribed by law (including extensions thereof) for filing the return for that taxable year. The election shall be made in the form and manner as the Franchise Tax Board may prescribe. The election may not be revoked except with the consent of the Franchise Tax Board."]
  -- CA:24382@RTC24382.199387753
  | .tax24382 =>
    ["(a) Section 216 of the Internal Revenue Code, relating to deduction of taxes, interest, and business depreciation by cooperative housing corporation tenant-stockholder, shall apply, except as otherwise provided.",
    "(b) Section 6282(b) of Public Law 100-647, relating to the effective date for distributions by cooperative housing corporations, shall apply."]
  -- CA:24383@RTC24383.2000862153
  | .tax24383 =>
    ["(a) Every taxpayer, at the election of the taxpayer, shall be entitled to a deduction of the cost of repairing or remodeling any building, facility or transportation vehicle owned or leased by the taxpayer at the time of such repairing or remodeling, in order to permit handicapped or elderly individuals to enter or leave such building, facility or transportation vehicle, to increase the access handicapped or elderly individuals would have to such building, facility or transportation vehicle, or to allow handicapped or elderly individuals more effective use of the building, facility or transportation vehicle, provided that the repair or remodeling meets one or more standards established pursuant to Section 4450 or 4451 of the Government Code. In the absence of such state standards, those standards established by the Secretary of the Treasury of the United States with the concurrence of the Architectural and Transportation Barriers Compliance Board shall be used. The installation of emergency egress/safe area refuge systems shall be eligible for such deductions.",
    "(b) The deduction authorized by this section shall be taken with respect to the taxable year in which such repairing or remodeling is completed.",
    "(c) The deduction provided by this section with respect to any taxable year shall be in lieu of any deduction with respect to such repairing or remodeling relating to exhaustion, wear and tear or obsolescence. If, however, the costs of that repair or remodeling exceed the limit set forth in subdivision (g), the remaining balance may be charged to capital account.",
    "(d) If any building, facility or transportation vehicle is owned by more than one person, a taxpayer may deduct a portion of the costs of such repairing or remodeling apportionate to the interest in such building, facility or transportation vehicle which is owned by the taxpayer.",
    "(e) For purposes of this section, “building, facility or transportation vehicle” means a building, facility or transportation vehicle, or part thereof, which is intended to be used, and is actually used, by the taxpayer or the general public, in the taxpayer’s business or trade.",
    "(f) For purposes of this section, “handicapped individual” means any individual who has a physical or mental disability (including, but not limited to, blindness or deafness) which for such individual constitutes or results in a functional limitation to employment, or who has any physical or mental impairment (including, but not limited to, a sight or hearing impairment) which substantially limits one or more major life activities of such individual, and “elderly individual” means an individual who is 65 years of age or older.",
    "(g) The deduction authorized by this section shall not exceed fifteen thousand dollars ($15,000) with respect to any taxpayer for any taxable year.",
    "(h) The Franchise Tax Board shall prescribe such regulations as may be necessary to carry out the provisions of this section.",
    "(i) This section shall apply to taxable years beginning after December 31, 1976.",
    "(j) (1) The State Fire Marshal in cooperation with the Department of Rehabilitation and the Department of Aging shall adopt building standards and regulations for emergency egress/safe area refuge systems. The building standards and regulations shall include, but not be limited to, minimum requirements for safety, reliability, durability and usability. Emergency egress/safe area refuge systems that comply with the building standards and regulations adopted pursuant to this section shall be eligible for the deduction provided by this section.",
    "(2) It is the intent of the Legislature that this section and the building standards adopted pursuant to this section do not supersede more restrictive building standards and regulations adopted by the state and local governments.",
    "(k) “Emergency egress/safe area refuge system” shall include, but not be limited to, all of the following:",
    "(1) A building floor divided into not less than two compartments by not less than one-hour fire-resistive construction. Each door opening in the construction shall be protected by a twenty minute fire-resistive assembly as defined in regulations of the State Fire Marshal. Duct openings shall be protected by single-blade or curtain-type fire dampers to restrict the passage of smoke or flame. The smaller of the compartmental areas shall be not less than one-fourth the floor area of the story. Each such compartment shall contain a stairway or elevator or other means of ready egress from the building.",
    "(2) A fire alarm system defined in regulations by the State Fire Marshal.",
    "(3) Use of existing exiting systems and warning devices when practical, including, but not limited to, stairways, elevators, and fire alarms.",
    "(4) Accommodations for wheelchairs and all attached wheelchair equipment, as well as wheelchair occupants.",
    "(5) Its own power source."]
  -- CA:24404@RTC24404.2000862155
  | .tax24404 =>
    ["In the case of farmers, fruit growers, or like associations organized and operated in whole or in part on a cooperative or mutual basis, (a) for the purpose of marketing the products of members or other producers, and turning back to them the proceeds of sales, less the necessary marketing expenses, which may include reasonable reserves, on the basis of either the quantity or the value of the products furnished by them, or (b) for the purpose of purchasing, or producing, supplies and equipment for the use of members or other persons, and turning over such supplies and equipment to them at actual cost, plus necessary expenses, all income resulting from or arising out of such business activities for or with their members carried on by them or their agents; or when done on a nonprofit basis for or with nonmembers.",
    "For the purposes of this section “all income resulting from or arising out of such business activities for or with their members” shall include all amounts, whether or not derived from patronage, allocated to members during the taxable year. Amounts allocated include cash, merchandise, capital stock, revolving fund certificates, certificates of indebtedness, retain certificates, letters of advice, or written instruments which in some other manner disclose to each member the dollar amount allocated to him. Allocations made after the close of the taxable year and on or before the fifteenth day of the ninth month following the close of such year shall be considered as made on the last day of such taxable year to the extent the allocations are attributable to income derived before the close of such year."]
  -- CA:24405@RTC24405.199311212
  | .tax24405 =>
    ["(a) In the case of other associations organized and operated in whole or in part on a cooperative or a mutual basis, all income resulting from or arising out of business activities for or with their members carried on by them or their agents, or when done on a nonprofit basis for or with nonmembers, shall be an allowable deduction. However, the deduction allowable under this section shall not apply to those cooperative or mutual associations whose income is principally derived from the sale in the regular course of business of tangible personal property other than water, agricultural products, or food sold at wholesale.",
    "(b) For the purposes of subdivision (a), “food sold at wholesale” means a sale of food to anyone engaged in the business of selling food who holds a seller’s permit issued pursuant to Section 6066, and who at the time of purchasing the food either:",
    "(1) Intends to sell it in the regular course of business.",
    "(2) Is unable to ascertain at the time of purchase whether the food will be sold or used for some other purpose.",
    "(c) For the purposes of subdivision (a), a credit union’s activities are “for or with” the members of the credit union if the activities involve the investment of surplus member savings capital in investments permitted for credit unions pursuant to Sections 14406, 14652, 14653, 14653.5, 14654, 14655, and 14656 of the Financial Code. “Surplus member savings capital” means the savings capital of credit union members which is in excess of the amount of savings capital which is loaned to members of the credit union. The term “savings capital” shall have the meaning set forth in subdivision (a) of Section 14400 of the Financial Code.",
    "(d) For purposes of subdivision (a), “income resulting from or arising out of business activities for or with their members” includes, but is not limited to, all income resulting from reciprocal transactions with member credit unions."]
  -- CA:24406@RTC24406.19611934
  | .tax24406 =>
    ["In the case of other associations organized and operated as co-operative corporations pursuant to Part 2 (commencing with Section 12200), Division 3, Title 1 of the Corporations Code, whose income is principally derived from the sale in the regular course of business of tangible personal property other than water, agricultural products or food sold at wholesale, all patronage refunds paid or accrued to patrons if the patronage refunds are made and allocated as follows:",
    "(a) Made pursuant to a pre-existing obligation which is created by the association’s bylaws or other written instrument.",
    "(b) Made from earnings which are attributable to business done by the association with the patrons to whom the patronage refunds are made, and allocated ratably according to patronage.",
    "(c) Allocated, and the patrons to whom the patronage refunds are to be made are notified of the allocation, on or before the due date for the filing of the association’s franchise tax return, including any extension of time, pursuant to this part, for the year in which the patronage occurred."]
  -- CA:24406.5@RTC24406.5.19893493
  | .tax24406z5 =>
    ["(a) In the case of gas producers’ cooperative associations organized and operated as cooperative corporations pursuant to Chapter 1 (commencing with Section 3001) of Part 4 of Division 1 of the Public Utilities Code, whose income is principally derived from the sale in the regular course of business of tangible personal property other than water, agricultural products or food sold at wholesale, all patronage refunds paid or accrued to patrons if the patronage refunds are made and allocated as follows:",
    "(1) Made pursuant to a preexisting obligation which is created by the association’s bylaws or other written instrument.",
    "(2) Made from earnings which are attributable to business done by the association with the patrons to whom the patronage refunds are made, and allocated ratably according to patronage.",
    "(3) Allocated, and the patrons to whom the patronage refunds are to be made are notified of the allocation, on or before the due date for the filing of the association’s franchise tax return, including any extension of time, pursuant to this part, for the year in which the patronage occurred.",
    "(b) Each cooperative corporation shall certify to the Franchise Tax Board its eligibility for the deduction provided by this section. Certification shall be made at the time and in the manner prescribed by the Franchise Tax Board in forms or instructions."]
  -- CA:24414@RTC24414.199387817
  | .tax24414 =>
    ["(a) Section 195 of the Internal Revenue Code, relating to startup expenditures, shall apply, except as otherwise provided.",
    "(b) References to Sections 163(a), 164, 165, and 174 of the Internal Revenue Code, relating to interest, taxes, losses, and research and experimental expenditures, are modified to refer to Sections 24344, 24345, 24347, and 24365, respectively."]
  -- CA:17278@RTC17278.198412762
  | .tax17278 =>
    ["(a) To the extent specified in subdivision (b), there shall be allowed as a deduction to a taxpayer those payments of the taxpayer which are made pursuant to an interindemnity arrangement specified in Section 1280.7 of the Insurance Code and which are paid to a trust of members of a cooperative corporation organized and operated under Part 2 (commencing with Section 12200) of Division 3 of Title 1 of the Corporations Code and the members of which consist solely of physicians and surgeons licensed in this state.",
    "(b) The deduction authorized by subdivision (a) shall be taken with respect to the taxable year in which the payment is made and shall be taken only to the extent that the payment does not exceed the amount which would otherwise be payable to an independent insurance company for similar coverage for medical malpractice insurance in that taxable year. Any portion of the payment in excess of that amount shall be treated as a payment under the interindemnity arrangement for five succeeding taxable years and may be carried forward as a deduction to those five succeeding taxable years until used. The deduction shall be applied first to the earliest years possible.",
    "(c) In the event any payment is refunded by the trust to the taxpayer for any reason, the payment shall be included in the taxpayer’s income for the taxable year in which it is received to the extent that the payment or any portion thereof was taken as a deduction in any earlier taxable year.",
    "(d) Any refund of a payment which is made by a trust to a taxpayer shall be reported by the trust to the Franchise Tax Board in the year in which the refund is made. The trust shall furnish the taxpayer with a copy of that report. In the case of any payment to be made to a taxpayer who is not a resident of the State of California in the year in which the refund is made, the Franchise Tax Board may, by regulation, require the trust to withhold an amount from the refund, determined by the Franchise Tax Board to reasonably represent the amount of tax due when that refund is included with other income of the taxpayer, and to transmit the amount withheld to the Franchise Tax Board at a time as it may designate.",
    "(e) For purposes of this section:",
    "(1) “Payment” means a contribution to or an assessment by an interindemnity arrangement described in Section 1280.7 of the Insurance Code.",
    "(2) “Taxpayer” means a physician or surgeon licensed in this state who is a participating member in an interindemnity arrangement described in Section 1280.7 of the Insurance Code.",
    "(3) “Trust” means a trust described in subdivision (a).",
    "(f) Upon request, the trust shall submit to the Franchise Tax Board the names and membership dates of all participating doctors.",
    "(g) The Franchise Tax Board shall prescribe those regulations as may be necessary to carry out the purposes of this section."]
  -- CA:24415@RTC24415.2000862158
  | .tax24415 =>
    ["(a) To the extent specified in subdivision (b), there shall be allowed as a deduction to a taxpayer those payments of the taxpayer which are made pursuant to an interindemnity arrangement specified in Section 1280.7 of the Insurance Code and which are paid to a trust of members of a cooperative corporation organized and operated under Part 2 (commencing with Section 12200) of Division 3 of Title 1 of the Corporations Code and the members of which consist solely of physicians and surgeons licensed in this state.",
    "(b) The deduction authorized by subdivision (a) shall be taken with respect to the taxable year in which the payment is made and shall be taken only to the extent that the payment does not exceed the amount which would otherwise be payable to an independent insurance company for similar coverage for medical malpractice insurance in that taxable year. Any portion of the payment in excess of that amount shall be treated as a payment under the interindemnity arrangement for five succeeding taxable years and may be carried forward as a deduction to those five succeeding taxable years until used. The deduction shall be applied first to the earliest years possible.",
    "(c) In the event any payment is refunded by the trust to the taxpayer for any reason, the payment shall be included in the taxpayer’s income for the taxable year in which it is received to the extent that the payment or any portion thereof was taken as a deduction in any earlier taxable year.",
    "(d) Any refund of a payment which is made by a trust to a taxpayer shall be reported by the trust to the Franchise Tax Board in the year in which the refund is made. The trust shall furnish the taxpayer with a copy of that report. In the case of any payment to be made to a taxpayer who is not a resident of the State of California in the year in which the refund is made, the Franchise Tax Board may, by regulation, require the trust to withhold an amount from the refund, determined by the Franchise Tax Board to reasonably represent the amount of tax due when that refund is included with other income of the taxpayer, and to transmit the amount withheld to the Franchise Tax Board at a time as it may designate.",
    "(e) For purposes of this section:",
    "(1) “Payment” means a contribution to or an assessment by an interindemnity arrangement described in Section 1280.7 of the Insurance Code.",
    "(2) “Taxpayer” means a corporation whose shares are held by a physician and surgeon, or physicians and surgeons, licensed in this state which is a participating member in an interindemnity arrangement described in Section 1280.7 of the Insurance Code.",
    "(3) “Trust” means a trust described in subdivision (a).",
    "(f) Upon request, the trust shall submit to the Franchise Tax Board the names and membership dates of all participating corporations.",
    "(g) The Franchise Tax Board shall prescribe those regulations as may be necessary to carry out the purposes of this section."]
  -- US:269
  | .us269 =>
    ["If—",
    "any person or persons acquire, directly or indirectly, control of a corporation, or",
    "any corporation acquires, directly or indirectly, property of another corporation, not controlled, directly or indirectly, immediately before such acquisition, by such acquiring corporation or its stockholders, the basis of which property, in the hands of the acquiring corporation, is determined by reference to the basis in the hands of the transferor corporation,",
    "and the principal purpose for which such acquisition was made is evasion or avoidance of Federal income tax by securing the benefit of a deduction, credit, or other allowance which such person or corporation would not otherwise enjoy, then the Secretary may disallow such deduction, credit, or other allowance. For purposes of paragraphs (1) and (2), control means the ownership of stock possessing at least 50 percent of the total combined voting power of all classes of stock entitled to vote or at least 50 percent of the total value of shares of all classes of stock of the corporation.",
    "If—",
    "there is a qualified stock purchase by a corporation of another corporation,",
    "an election is not made under section 338 with respect to such purchase,",
    "the acquired corporation is liquidated pursuant to a plan of liquidation adopted not more than 2 years after the acquisition date, and",
    "the principal purpose for such liquidation is the evasion or avoidance of Federal income tax by securing the benefit of a deduction, credit, or other allowance which the acquiring corporation would not otherwise enjoy,",
    "then the Secretary may disallow such deduction, credit, or other allowance.",
    "For purposes of paragraph (1), the terms “qualified stock purchase” and “acquisition date” have the same respective meanings as when used in section 338.",
    "In any case to which subsection (a) or (b) applies the Secretary is authorized—",
    "to allow as a deduction, credit, or allowance any part of any amount disallowed by such subsection, if he determines that such allowance will not result in the evasion or avoidance of Federal income tax for which the acquisition was made; or",
    "to distribute, apportion, or allocate gross income, and distribute, apportion, or allocate the deductions, credits, or allowances the benefit of which was sought to be secured, between or among the corporations, or properties, or parts thereof, involved, and to allow such deductions, credits, or allowances so distributed, apportioned, or allocated, but to give effect to such allowance only to such extent as he determines will not result in the evasion or avoidance of Federal income tax for which the acquisition was made; or",
    "to exercise his powers in part under paragraph (1) and in part under paragraph (2)."]
  -- CA:24431@RTC24431.19851461111
  | .tax24431 =>
    ["(a) If—",
    "(1) Any person or persons acquire, or acquired on or after October 8, 1940, directly or indirectly, control of a corporation; or",
    "(2) Any corporation acquires, or acquired on or after October 8, 1940, directly or indirectly, property of another corporation, not controlled, directly or indirectly, immediately before such acquisition, by such acquiring corporation or its stockholders, the basis of which property, in the hands of the acquiring corporation, is determined by reference to the basis in the hands of the transferor corporation;",
    "and the principal purpose for which such acquisition was made is evasion or avoidance of tax under this part by securing the benefit of a deduction, credit, or other allowance which such person or corporation would not otherwise enjoy, then such deduction, credit, or other allowance shall not be allowed. For purposes of this subdivision, control means the ownership of stock possessing at least 50 percent of the total combined voting power of all classes of stock entitled to vote or at least 50 percent of the total value of shares of all classes of stock of the corporation.",
    "(b) (1) If—",
    "(A) There is a qualified stock purchase by a corporation of another corporation,",
    "(B) An election is not made under Section 24519 with respect to that purchase,",
    "(C) The acquired corporation is liquidated pursuant to a plan of liquidation adopted not more than two years after the acquisition date, and",
    "(D) The principal purpose for that liquidation is the evasion or avoidance of tax under this part by securing the benefit of a deduction, credit, or other allowance which the acquiring corporation would not otherwise enjoy,",
    "then the Franchise Tax Board may disallow that deduction, credit, or other allowance.",
    "(2) For purposes of paragraph (1), the terms “qualified stock purchase” and “acquisition date” have the same respective meanings as when used in Section 24519.",
    "(c) In any case to which subdivision (a) applies, the Franchise Tax Board may do any of the following:",
    "(1) Allow as a deduction, credit, or allowance any part of any amount disallowed by that section, if it determines that such allowance will not result in the evasion or avoidance of tax under this part for which the acquisition was made.",
    "(2) Distribute, apportion, or allocate gross income, and distribute, apportion, or allocate the deductions, credits, or allowances the benefit of which was sought to be secured, between or among the corporations, or properties, or parts thereof, involved, and to allow those deductions, credits, or allowances so distributed, apportioned, or allocated, but to give effect to that allowance only to the extent which it determines shall not result in the evasion or avoidance of tax under this part for which the acquisition was made.",
    "(3) Exercise its powers, in part, under paragraph (1) and, in part, under paragraph (2)."]
  -- US:271
  | .us271 =>
    ["In the case of a taxpayer (other than a bank as defined in section 581) no deduction shall be allowed under section 166 (relating to bad debts) or under section 165(g) (relating to worthlessness of securities) by reason of the worthlessness of any debt owed by a political party.",
    "For purposes of subsection (a), the term “political party” means—",
    "a political party;",
    "a national, State, or local committee of a political party; or",
    "a committee, association, or organization which accepts contributions or makes expenditures for the purpose of influencing or attempting to influence the election of presidential or vice-presidential electors or of any individual whose name is presented for election to any Federal, State, or local elective public office, whether or not such individual is elected.",
    "For purposes of paragraph (1)(C), the term “contributions” includes a gift, subscription, loan, advance, or deposit, of money, or anything of value, and includes a contract, promise, or agreement to make a contribution, whether or not legally enforceable.",
    "For purposes of paragraph (1)(C), the term “expenditures” includes a payment, distribution, loan, advance, deposit, or gift, of money, or anything of value, and includes a contract, promise, or agreement to make an expenditure, whether or not legally enforceable.",
    "In the case of a taxpayer who uses an accrual method of accounting, subsection (a) shall not apply to a debt which accrued as a receivable on a bona fide sale of goods or services in the ordinary course of the taxpayer’s trade or business if—",
    "for the taxable year in which such receivable accrued, more than 30 percent of all receivables which accrued in the ordinary course of the trades and businesses of the taxpayer were due from political parties, and",
    "the taxpayer made substantial continuing efforts to collect on the debt."]
  -- CA:24434@RTC24434.2000862166
  | .tax24434 =>
    ["(a) In the case of a taxpayer (other than a bank as defined in Section 23039) no deduction shall be allowed under Section 24347 or 24348 by reason of the worthlessness of any debt owed by a political party.",
    "(b) (1) For purposes of subdivision (a), the term “political party” means any of the following:",
    "(A) A political party.",
    "(B) A national, state, or local committee of a political party.",
    "(C) A committee, association, or organization which accepts contributions or makes expenditures for the purpose of influencing or attempting to influence the election of presidential or vice presidential electors or of any individual whose name is presented for election to any federal, state, or local elective public office, whether or not such individual is elected.",
    "(2) For purposes of paragraph (1)(C), the term “contributions” includes a gift, subscription, loan, advance, or deposit, of money, or anything of value, and includes a contract, promise, or agreement to make a contribution, whether or not legally enforceable.",
    "(3) For purposes of paragraph (1)(C), the term “expenditures” includes a payment, distribution, loan, advance, deposit, or gift, of money, or anything of value, and includes a contract, promise, or agreement to make an expenditure, whether or not legally enforceable.",
    "(c) In the case of a taxpayer who uses an accrual method of accounting, subdivision (a) shall not apply to a debt which accrued as a receivable on a bona fide sale of goods or services in the ordinary course of a taxpayer’s trade or business if both of the following apply:",
    "(1) For the taxable year in which the receivable accrued, more than 30 percent of all receivables which accrued in the ordinary course of the trades or businesses of the taxpayer were due from political parties.",
    "(2) The taxpayer made substantial continuing efforts to collect on the debt."]
  -- US:279
  | .us279 =>
    ["No deduction shall be allowed for any interest paid or incurred by a corporation during the taxable year with respect to its corporate acquisition indebtedness to the extent that such interest exceeds—",
    "$5,000,000, reduced by",
    "the amount of interest paid or incurred by such corporation during such year on obligations (A) issued to provide consideration for an acquisition described in paragraph (1) of subsection (b), but (B) which are not corporate acquisition indebtedness.",
    "For purposes of this section, the term “corporate acquisition indebtedness” means any obligation evidenced by a bond, debenture, note, or certificate or other evidence of indebtedness issued by a corporation (hereinafter in this section referred to as “issuing corporation”) if—",
    "such obligation is issued to provide consideration for the acquisition of—",
    "stock in another corporation (hereinafter in this section referred to as “acquired corporation”), or",
    "assets of another corporation (hereinafter in this section referred to as “acquired corporation”) pursuant to a plan under which at least two-thirds (in value) of all the assets (excluding money) used in trades and businesses carried on by such corporation are acquired,",
    "such obligation is either—",
    "subordinated to the claims of trade creditors of the issuing corporation generally, or",
    "expressly subordinated in right of payment to the payment of any substantial amount of unsecured indebtedness, whether outstanding or subsequently issued, of the issuing corporation,",
    "the bond or other evidence of indebtedness is either—",
    "convertible directly or indirectly into stock of the issuing corporation, or",
    "part of an investment unit or other arrangement which includes, in addition to such bond or other evidence of indebtedness, an option to acquire, directly or indirectly, stock in the issuing corporation, and",
    "as of a day determined under subsection (c)(1), either—",
    "the ratio of debt to equity (as defined in subsection (c)(2)) of the issuing corporation exceeds 2 to 1, or",
    "the projected earnings (as defined in subsection (c)(3)) do not exceed 3 times the annual interest to be paid or incurred (determined under subsection (c)(4)).",
    "For purposes of subsection (b)(4)—",
    "Determinations are to be made as of the last day of any taxable year of the issuing corporation in which it issues any obligation to provide consideration for an acquisition described in subsection (b)(1) of stock in, or assets of, the acquired corporation.",
    "The term “ratio of debt to equity” means the ratio which the total indebtedness of the issuing corporation bears to the sum of its money and all its other assets (in an amount equal to their adjusted basis for determining gain) less such total indebtedness.",
    "The term “projected earnings” means the “average annual earnings” (as defined in subparagraph (B)) of—",
    "the issuing corporation only, if clause (ii) does not apply, or",
    "both the issuing corporation and the acquired corporation, in any case where the issuing corporation has acquired control (as defined in section 368(c)), or has acquired substantially all of the properties, of the acquired corporation.",
    "The average annual earnings referred to in subparagraph (A) is, for any corporation, the amount of its earnings and profits for any 3-year period ending with the last day of a taxable year of the issuing corporation described in paragraph (1), computed without reduction for—",
    "interest paid or incurred,",
    "depreciation or amortization allowed under this chapter,",
    "liability for tax under this chapter, and",
    "distributions to which section 301(c)(1) applies (other than such distributions from the acquired to the issuing corporation),",
    "and reduced to an annual average for such 3-year period pursuant to regulations prescribed by the Secretary. Such regulations shall include rules for cases where any corporation was not in existence for all of such 3-year period or such period includes only a portion of a taxable year of any corporation.",
    "The term “annual interest to be paid or incurred” means—",
    "if subparagraph (B) does not apply, the annual interest to be paid or incurred by the issuing corporation only, determined by reference to its total indebtedness outstanding, or",
    "if projected earnings are determined under clause (ii) of paragraph (3)(A), the annual interest to be paid or incurred by both the issuing corporation and the acquired corporation, determined by reference to their combined total indebtedness outstanding.",
    "With respect to any corporation which is a bank (as defined in section 581) or is primarily engaged in a lending or finance business—",
    "in determining under paragraph (2) the ratio of debt to equity of such corporation (or of the affiliated group of which such corporation is a member), the total indebtedness of such corporation (and the assets of such corporation) shall be reduced by an amount equal to the total indebtedness owed to such corporation which arises out of the banking business of such corporation, or out of the lending or finance business of such corporation, as the case may be;",
    "in determining under paragraph (4) the annual interest to be paid or incurred by such corporation (or by the issuing and acquired corporations referred to in paragraph (4)(B) or by the affiliated group of which such corporation is a member) the amount of such interest (determined without regard to this paragraph) shall be reduced by an amount which bears the same ratio to the amount of such interest as the amount of the reduction for the taxable year under subparagraph (A) bears to the total indebtedness of such corporation; and",
    "in determining under paragraph (3)(B) the average annual earnings, the amount of the earnings and profits for the 3-year period shall be reduced by the sum of the reductions under subparagraph (B) for such period.",
    "For purposes of this paragraph, the term “lending or finance business” means a business of making loans or purchasing or discounting accounts receivable, notes, or installment obligations.",
    "In applying this section—",
    "The deduction of interest on any obligation shall not be disallowed under subsection (a) before the first taxable year of the issuing corporation as of the last day of which the application of either subparagraph (A) or subparagraph (B) of subsection (b)(4) results in such obligation being corporate acquisition indebtedness.",
    "Except as provided in paragraphs (3), (4), and (5), if an obligation is determined to be corporate acquisition indebtedness as of the last day of any taxable year of the issuing corporation, it shall be corporate acquisition indebtedness for such taxable year and all subsequent taxable years.",
    "If an obligation is determined to be corporate acquisition indebtedness as of the close of a taxable year of the issuing corporation in which clause (i) of subsection (c)(3)(A) applied, but would not be corporate acquisition indebtedness if the determination were made as of the close of the first taxable year of such corporation thereafter in which clause (ii) of subsection (c)(3)(A) could apply, such obligation shall be considered not to be corporate acquisition indebtedness for such later taxable year and all taxable years thereafter.",
    "If an obligation which has been determined to be corporate acquisition indebtedness for any taxable year would not be such indebtedness for each of any 3 consecutive taxable years thereafter if subsection (b)(4) were applied as of the close of each of such 3 years, then such obligation shall not be corporate acquisition indebtedness for all taxable years after such 3 consecutive taxable years.",
    "In the case of obligations issued to provide consideration for the acquisition of stock in another corporation, such obligations shall be corporate acquisition indebtedness for a taxable year only if at some time before the close of such year the issuing corporation owns 5 percent or more of the total combined voting power of all classes of stock entitled to vote of such other corporation.",
    "An acquisition of stock of a corporation of which the issuing corporation is in control (as defined in section 368(c)) in a transaction in which gain or loss is not recognized shall be deemed an acquisition described in paragraph (1) of subsection (b) only if immediately before such transaction (1) the acquired corporation was in existence, and (2) the issuing corporation was not in control (as defined in section 368(c)) of such corporation.",
    "For purposes of this section, the term “corporate acquisition indebtedness” does not include any indebtedness issued to any person to provide consideration for the acquisition of stock in, or assets of, any foreign corporation substantially all of the income of which, for the 3-year period ending with the date of such acquisition or for such part of such period as the foreign corporation was in existence, is from sources without the United States.",
    "In any case in which the issuing corporation is a member of an affiliated group, the application of this section shall be determined, pursuant to regulations prescribed by the Secretary, by treating all of the members of the affiliated group in the aggregate as the issuing corporation, except that the ratio of debt to equity of, projected earnings of, and annual interest to be paid or incurred by any corporation (other than the issuing corporation determined without regard to this subsection) shall be included in the determinations required under subparagraphs (A) and (B) of subsection (b)(4) as of any day only if such corporation is a member of the affiliated group on such day, and, in determining projected earnings of such corporation under subsection (c)(3), there shall be taken into account only the earnings and profits of such corporation for the period during which it was a member of the affiliated group. For purposes of the preceding sentence, the term “affiliated group” has the meaning assigned to such term by section 1504(a), except that all corporations other than the acquired corporation shall be treated as includible corporations (without any exclusion under section 1504(b)) and the acquired corporation shall not be treated as an includible corporation.",
    "For purposes of this section—",
    "Any extension, renewal, or refinancing of an obligation evidencing a preexisting indebtedness shall not be deemed to be the issuance of a new obligation.",
    "Any obligation which is corporate acquisition indebtedness of the issuing corporation is also corporate acquisition indebtedness of any corporation which becomes liable for such obligation as guarantor, endorser, or indemnitor or which assumes liability for such obligation in any transaction.",
    "No inference shall be drawn from any provision in this section that any instrument designated as a bond, debenture, note, or certificate or other evidence of indebtedness by its issuer represents an obligation or indebtedness of such issuer in applying any other provision of this title."]
  -- CA:24438@RTC24438.2000862169
  | .tax24438 =>
    ["(a) No deduction shall be allowed for any interest paid or incurred by a taxpayer during the taxable year with respect to its corporate acquisition indebtedness to the extent that such interest exceeds—",
    "(1) Five million dollars ($5,000,000), reduced by",
    "(2) The amount of interest paid or incurred by such corporation during such year on obligations (A) issued after December 31, 1967, to provide consideration for an acquisition described in paragraph (1) of subdivision (b), but (B) which are not corporate acquisition indebtedness.",
    "(b) For purposes of this section, the term “corporate acquisition indebtedness” means any obligation evidenced by a bond, debenture, note, or certificate or other evidence of indebtedness issued after October 9, 1969, by a corporation (hereinafter in this section referred to as “issuing corporation”) if—",
    "(1) Such obligation is issued to provide consideration for the acquisition of—",
    "(A) Stock in another corporation (hereinafter in this section referred to as “acquired corporation”), or",
    "(B) Assets of another corporation (hereinafter in this section referred to as “acquired corporation”) pursuant to a plan under which at least two-thirds (in value) of all the assets (excluding money) used in trades and businesses carried on by such corporation are acquired,",
    "(2) Such obligation is either—",
    "(A) Subordinated to the claims of trade creditors of the issuing corporation generally, or",
    "(B) Expressly subordinated in right of payment to the payment of any substantial amount of unsecured indebtedness, whether outstanding or subsequently issued, of the issuing corporation,",
    "(3) The bond or other evidence of indebtedness is either—",
    "(A) Convertible directly or indirectly into stock of the issuing corporation, or",
    "(B) Part of an investment unit or other arrangement which includes, in addition to such bond or other evidence of indebtedness, an option to acquire, directly or indirectly, stock in the issuing corporation, and",
    "(4) As of a day determined under paragraph (1) of subdivision (c) either—",
    "(A) The ratio of debt to equity (as defined in paragraph (2) of subdivision (c)) of the issuing corporation exceeds 2 to 1, or",
    "(B) The projected earnings (as defined in paragraph (3) of subdivision (c)), do not exceed three times the annual interest to be paid or incurred (determined under paragraph (4) of subdivision (c)).",
    "(c) For purposes of paragraph (4) of subdivision (b)—",
    "(1) Determinations are to be made as of the last day of any taxable year of the issuing corporation in which it issues any obligation to provide consideration for an acquisition described in paragraph (1) of subdivision (b) of stock in, or assets of, the acquired corporation.",
    "(2) The term “ratio of debt to equity” means the ratio which the total indebtedness of the issuing corporation bears to the sum of its money and all its other assets (in an amount equal to their adjusted basis for determining gain) less such total indebtedness.",
    "(3) (A) The term “projected earnings” means the “average annual earnings” (as defined in subparagraph (B)) of—",
    "(i) The issuing corporation only, if cause (ii) does not apply, or",
    "(ii) Both the issuing corporation and the acquired corporation, in any case where the issuing corporation has acquired control (as defined in Section 24564), or has acquired substantially all of the properties of the acquired corporation.",
    "(B) The average annual earnings referred to in subparagraph (A) is, for any corporation, the amount of its earnings and profits for any three-year period ending with the last day of a taxable year of the issuing corporation described in paragraph (1), computed without reduction for—",
    "(i) Interest paid or incurred,",
    "(ii) Depreciation or amortization allowed under this part,",
    "(iii) Liability for tax under this part, and",
    "(iv) Distributions to which Section 301(c)(1) of the Internal Revenue Code, relating to property distributions, applies (other than such distributions from the acquired to the issuing corporation), and reduced to an annual average for such three-year period pursuant to regulations prescribed by the Franchise Tax Board. Such regulations shall include rules for cases where any corporation was not in existence for all of such three-year period or such period includes only a portion of a taxable year of any corporation.",
    "(4) The term “annual interest to be paid or incurred” means—",
    "(A) If subparagraph (B) does not apply, the annual interest to be paid or incurred by the issuing corporation only, determined by reference to its total indebtedness outstanding, or",
    "(B) If projected earnings are determined under clause (ii) of subparagraph (A) of paragraph (3), the annual interest to be paid or incurred by both the issuing corporation and the acquired corporation, determined by reference to their combined total indebtedness outstanding.",
    "(5) With respect to any corporation which is a bank or is primarily engaged in a lending or finance business—",
    "(A) In determining under paragraph (2) the ratio of debt to equity of such corporation (or of the affiliated group of which such corporation is a member), the total indebtedness of such corporation (and the assets of such corporation) shall be reduced by an amount equal to the total indebtedness owed to such corporation which arises out of the banking business of such corporation, or out of the lending or finance business of such corporation, as the case may be;",
    "(B) In determining under paragraph (4) the annual interest to be paid or incurred by such corporation (or by the issuing and acquired corporations referred to in subparagraph (B) of paragraph (4) or by the affiliated group of which such corporation is a member) the amount of such interest (determined without regard to this paragraph) shall be reduced by an amount which bears the same ratio to the amount of such interest as the amount of the reduction for the taxable year under subparagraph (A) bears to the total indebtedness of such corporation; and",
    "(C) In determining under subparagraph (B) of paragraph (3), the average annual earnings, the amount of the earnings and profits for the three-year period shall be reduced by the sum of the reductions under subparagraph (B) for such period.",
    "For purposes of this paragraph, the term “lending or finance business” means a business of making loans or purchasing or discounting accounts receivable, notes, or installment obligations.",
    "(d) In applying this section—",
    "(1) The deduction of interest on any obligation shall not be disallowed under subdivision (a) before the first taxable year of the issuing corporation as of the last day of which the application of either subparagraph (A) or subparagraph (B) of paragraph (4) of subdivision (b) results in such obligation being corporate acquisition indebtedness.",
    "(2) Except as provided in paragraphs (3), (4), and (5), if an obligation is determined to be corporate acquisition indebtedness as of the last day of any taxable year of the issuing corporation, it shall be corporate acquisition indebtedness for such taxable year and all subsequent taxable years.",
    "(3) If an obligation is determined to be corporate acquisition indebtedness as of the close of a taxable year of the issuing corporation in which clause (i) of subparagraph (A) of paragraph (3) of subdivision (c) applied, but would not be corporate acquisition indebtedness if the determination were made as of the close of the first taxable year of such corporation thereafter in which clause (ii) of subparagraph (A) of paragraph (3) of subdivision (c) could apply, such obligation shall be considered not to be corporate acquisition indebtedness for such later taxable year and all taxable years thereafter.",
    "(4) If an obligation which has been determined to be corporate acquisition indebtedness for any taxable year would not be such indebtedness for each of any three consecutive taxable years thereafter if paragraph (4) of subdivision (b) were applied as of the close of each of such three years, then such obligation shall not be corporate acquisition indebtedness for all taxable years after such three consecutive taxable years.",
    "(5) In the case of obligations issued to provide consideration for the acquisition of stock in another corporation, such obligations shall be corporate acquisition indebtedness for a taxable year only if the issuing corporation owns 5 percent or more of the total combined voting power of all classes of stock entitled to vote of such other corporation.",
    "(e) An acquisition of stock of a corporation of which the issuing corporation is in control (as defined in Section 24564) in a transaction in which gain or loss is not recognized shall be deemed an acquisition described in paragraph (1) of subdivision (b) only if immediately before such transaction (1) the acquired corporation was in existence, and (2) the issuing corporation was not in control (as defined in Section 24564) of such corporation.",
    "(f) For purposes of this section, the term “corporate acquisition indebtedness” does not include any indebtedness issued to any person to provide consideration for the acquisition of stock in, or assets of, any foreign corporation substantially all of the income of which, for the three-year period ending with the date of such acquisition or for such part of such period as the foreign corporation was in existence, is from sources without the United States.",
    "(g) In any case in which the issuing corporation is a member of an affiliated group, the application of this section shall be determined, pursuant to regulations prescribed by the Franchise Tax Board, by treating all of the members of the affiliated group in the aggregate as the issuing corporation, except that the ratio of debt to equity of, projected earnings of, and annual interest to be paid or incurred by any corporation (other than the issuing corporation determined without regard to this subdivision) shall be included in the determinations required under subparagraphs (A) and (B) of paragraph (4) of subdivision (b) as of any day only if such corporation is a member of the affiliated group on such day, and, in determining projected earnings of such corporation under paragraph (3) of subdivision (c), there shall be taken into account only the earnings and profits of such corporation for the period during which it was a member of the affiliated group. For purposes of this section, the term “affiliated group” has the meaning assigned to such term by Section 1504 of the Internal Revenue Code except that all corporations other than the acquired corporation shall be treated as includable corporations and the acquired corporation shall not be treated as an includable corporation.",
    "(h) For purposes of this section—",
    "(1) Any extension, renewal, or refinancing of an obligation evidencing a preexisting indebtedness shall not be deemed to be the issuance of a new obligation.",
    "(2) Any obligation which is corporate acquisition indebtedness of the issuing corporation is also corporate acquisition indebtedness of any corporation which becomes liable for such obligation as guarantor, endorser, or indemnitor or which assumes liability for such obligation in any transaction.",
    "(i) No inference shall be drawn from any provision in this section that any instrument designated as a bond, debenture, note, or certificate or other evidence of indebtedness by its issuer represents an obligation or indebtedness of such issuer in applying any other provision of this part.",
    "(j) This section shall apply to the determination of the allowability of the deduction of interest paid or incurred with respect to indebtedness incurred after December 31, 1970."]
  -- US:291
  | .us291 =>
    ["For purposes of this subtitle, in the case of a corporation—",
    "In the case of section 1250 property which is disposed of during the taxable year, 20 percent of the excess (if any) of—",
    "the amount which would be treated as ordinary income if such property was section 1245 property, over",
    "the amount treated as ordinary income under section 1250 (determined without regard to this paragraph),",
    "shall be treated as gain which is ordinary income under section 1250 and shall be recognized notwithstanding any other provision of this title. Under regulations prescribed by the Secretary, the provisions of this paragraph shall not apply to the disposition of any property to the extent section 1250(a) does not apply to such disposition by reason of section 1250(d).",
    "In the case of iron ore and coal (including lignite), the amount allowable as a deduction under section 613 with respect to any property (as defined in section 614) shall be reduced by 20 percent of the amount of the excess (if any) of—",
    "the amount of the deduction allowable under section 613 for the taxable year (determined without regard to this paragraph), over",
    "the adjusted basis of the property at the close of the taxable year (determined without regard to the depletion deduction for the taxable year).",
    "The amount allowable as a deduction under this chapter (determined without regard to this section) with respect to any financial institution preference item shall be reduced by 20 percent.",
    "If an election is made under section 169 with respect to any certified pollution control facility, the amortizable basis of such facility for purposes of such section shall be reduced by 20 percent.",
    "For purposes of this subtitle, in the case of a corporation—",
    "The amount allowable as a deduction for any taxable year (determined without regard to this section)—",
    "under section 263(c) in the case of an integrated oil company, or",
    "under section 616(a) or 617(a),",
    "shall be reduced by 30 percent.",
    "The amount not allowable as a deduction under section 263(c), 616(a), or 617(a) (as the case may be) for any taxable year by reason of paragraph (1) shall be allowable as a deduction ratably over the 60-month period beginning with the month in which the costs are paid or incurred.",
    "For purposes of section 1254, any deduction under paragraph (2) shall be treated as a deduction allowable under section 263(c), 616(a), or 617(a) (whichever is appropriate).",
    "For purposes of this subsection, the term “integrated oil company” means, with respect to any taxable year, any producer of crude oil to whom subsection (c) of section 613A does not apply by reason of paragraph (2) or (4) of section 613A(d).",
    "The portion of the adjusted basis of any property which is attributable to amounts to which paragraph (1) applied shall not be taken into account for purposes of determining depletion under section 611.",
    "For purposes of this subtitle—",
    "Section 168 shall apply with respect to that portion of the basis of any property not taken into account under section 169 by reason of subsection (a)(4).",
    "Subsection (a)(1) shall not apply to any section 1250 property which is part of a certified pollution control facility (within the meaning of section 169(d)(1)) with respect to which an election under section 169 was made.",
    "In the case of a real estate investment trust (as defined in section 856), the difference between the amounts described in subparagraphs (A) and (B) of subsection (a)(1) shall be reduced to the extent that a capital gain dividend (as defined in section 857(b)(3)(C), 1 1 See References in Text note below. applied without regard to this section) is treated as paid out of such difference. Any capital gain dividend treated as having been paid out of such difference to a shareholder which is an applicable corporation retains its character in the hands of the shareholder as gain from the disposition of section 1250 property for purposes of applying subsection (a)(1) to such shareholder.",
    "For purposes of this section—",
    "The term “financial institution preference item” includes the following:",
    "",
    "In the case of a financial institution which is a bank (as defined in section 585(a)(2)), the amount of interest on indebtedness incurred or continued to purchase or carry obligations acquired after December 31, 1982 , and before August 8, 1986 , the interest on which is exempt from taxes for the taxable year, to the extent that a deduction would (but for this paragraph or section 265(b)) be allowable with respect to such interest for such taxable year.",
    "Unless the taxpayer (under regulations prescribed by the Secretary) establishes otherwise, the amount determined under clause (i) shall be an amount which bears the same ratio to the aggregate amount allowable (determined without regard to this section and section 265(b)) to the taxpayer as a deduction for interest for the taxable year as—",
    "the taxpayer’s average adjusted basis (within the meaning of section 1016) of obligations described in clause (i), bears to",
    "such average adjusted basis for all assets of the taxpayer.",
    "For purposes of this subparagraph, the term “interest” includes amounts (whether or not designated as interest) paid in respect of deposits, investment certificates, or withdrawable or repurchasable shares.",
    "",
    "For application of this subparagraph to certain obligations issued after August 7, 1986 , see section 265(b)(3). That portion of any obligation not taken into account under paragraph (2)(A) of section 265(b) by reason of paragraph (7) of such section shall be treated for purposes of this section as having been acquired on August 7, 1986 .",
    "The terms “section 1245 property” and “section 1250 property” have the meanings given such terms by sections 1245(a)(3) and 1250(c), respectively."]
  -- CA:24449@RTC24449.200248812
  | .tax24449 =>
    ["(a) Section 291 of the Internal Revenue Code, relating to special rules relating to corporate preference items, shall apply, except as otherwise provided.",
    "(b) The reference in Section 291(b)(1) of the Internal Revenue Code to “Section 263(c)” shall be modified to mean the deduction under Section 24423 of this part."]
  -- CA:24422@RTC24422.2011296285
  | .tax24422 =>
    ["No deduction shall be allowed for both of the following:",
    "(a) Any amount paid out for new buildings or for permanent improvements or betterments made to increase the value of any property or estate. This subdivision shall not apply to:",
    "(1) Expenditures for the development of mines or deposits deductible under Section 616 of the Internal Revenue Code.",
    "(2) Soil and water conservation expenditures deductible under Section 24369.",
    "(3) Expenditures for farmers for fertilizer, etc., deductible under Section 24377.",
    "(4) Research and experimental expenditures deductible under Section 24365.",
    "(5) Expenditures for which a deduction is allowed under Section 24356.7.",
    "(6) Expenditures for removal of architectural and transportation barriers to the handicapped and elderly that the taxpayer elects to deduct under Section 24383.",
    "(b) Any amount expended in restoring property or in making good the exhaustion thereof for which an allowance is or has been made."]
  -- CA:24422.3@RTC24422.3.20193927
  | .tax24422z3 =>
    ["(a) Section 263A of the Internal Revenue Code, relating to capitalization and inclusion in inventory costs of certain expenses, shall apply, except as otherwise provided.",
    "(b) (1) For taxable years beginning on or after January 1, 2019, the amendments made by Section 13102(b) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 263A of the Internal Revenue Code, relating to capitalization and inclusion in inventory cost of certain expenses, shall apply, except as otherwise provided.",
    "(2) (A) Any change in method of accounting made pursuant to this subdivision shall be treated for purposes of applying Section 24721, as initiated by the taxpayer and made with the consent of the Franchise Tax Board.",
    "(B) Section 13102(e)(1) of the Tax Cuts and Jobs Act (Public Law 115-97) does not apply to this subdivision.",
    "(C) Notwithstanding subparagraph (B), a taxpayer may elect to apply the provisions of this subdivision to taxable years beginning on or after January 1, 2018, and before January 1, 2019."]
  -- CA:17563.51@RTC17563.51.20193914
  | .tax17563z51 =>
    ["(a) For taxable years beginning on or after January 1, 2019, the amendments made by Section 13102(a) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 447 of the Internal Revenue Code, relating to method of accounting for corporations engaged in farming, shall apply, except as otherwise provided.",
    "(b) For taxable years beginning on or after January 1, 2019, the amendments made by Section 13102(e)(2) of the Tax Cuts and Jobs Act (Public Law 115-97), relating to preservation of suspense account rules with respect to any existing suspense accounts, shall apply to any suspense account existing as of the effective date of the act adding this subdivision.",
    "(c) For taxable years beginning on or after January 1, 2019, the amendments made by Section 13102(a) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 448 of the Internal Revenue Code, relating to limitation on use of cash method of accounting, shall apply, except as otherwise provided.",
    "(d) For taxable years beginning on or after January 1, 2019, the amendments made by Section 13102(b) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 263A of the Internal Revenue Code, relating to capitalization and inclusion in inventory cost of certain expenses, shall apply, except as otherwise provided.",
    "(e) For taxable years beginning on or after January 1, 2019, the amendments made by Section 13102(c) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 471 of the Internal Revenue Code, relating to the general rule for inventories, shall apply, except as otherwise provided.",
    "(f) (1) Any change in method of accounting made pursuant to this section shall be treated for purposes of applying Section 481 of the Internal Revenue Code, as applicable for California purposes under Section 17551, as initiated by the taxpayer and made with the consent of the Franchise Tax Board.",
    "(2) Section 13102(e)(1) of the Tax Cuts and Jobs Act (Public Law 115-97) does not apply to subdivisions (a) to (e), inclusive.",
    "(3) (A) Notwithstanding paragraph (2) and except as provided in subparagraph (B), a taxpayer may elect to apply the provisions of this section to taxable years beginning on or after January 1, 2018, and before January 1, 2019.",
    "(B) Notwithstanding paragraph (2), a taxpayer may elect to apply the provisions of subdivision (b) to suspense accounts established before the effective date of the act adding this subdivision."]
  -- CA:17282@RTC17282.2012162171
  | .tax17282 =>
    ["(a) In computing taxable income, deductions, including deductions for cost of goods sold, shall not be allowed to any taxpayer from any of his or her gross income directly derived from any act or omission of criminal profiteering activity, as defined in Section 186.2 of the Penal Code, or as defined in Chapter 6 (commencing with Section 11350) of Division 10 of the Health and Safety Code, or Article 5 (commencing with Section 750) of Chapter 1 of Part 2 of Division 1 of the Insurance Code; and deductions shall not be allowed to any taxpayer from any of his or her gross income derived from any other activities which directly tend to promote or to further, or are directly connected or associated with, those acts or omissions.",
    "(b) A prior, final determination by a court of competent jurisdiction of this state in any criminal proceedings or any proceeding in which the state, county, city and county, city, or other political subdivision was a party thereto on the merits of the legality of the activities of a taxpayer, or predecessor in interest of a taxpayer, shall be required in order for subdivision (a) to apply and shall be binding upon the Franchise Tax Board and the State Board of Equalization.",
    "(c) (1) Except as provided in paragraphs (2) and (3), this section shall be applied with respect to taxable years that have not been closed by a statute of limitations, res judicata, or otherwise as of September 14, 1982.",
    "(2) The amendments made to this section by Chapter 962 of the Statutes of 1984 shall be applied with respect to taxable years that have not been closed by a statute of limitations, res judicata, or otherwise as of January 1, 1985.",
    "(3) The amendments made to this section by Chapter 454 of the Statutes of 2011 shall be applied with respect to taxable years that have not been closed by a statute of limitations, res judicata, or otherwise as of the effective date of that act."]
  -- CA:24436.1@RTC24436.1.2012162173
  | .tax24436z1 =>
    ["(a) In computing net income, deductions, including deductions for cost of goods sold, shall not be allowed to any taxpayer from any of its gross income directly derived from any act or omission of criminal profiteering activity, as defined in Section 186.2 of the Penal Code, or as defined in Chapter 6 (commencing with Section 11350) of Division 10 of the Health and Safety Code, or Article 5 (commencing with Section 750) of Chapter 1 of Part 2 of Division 1 of the Insurance Code; and deductions shall not be allowed to any taxpayer on any of its gross income derived from any other activities which directly tend to promote or to further, or are directly connected or associated with, those acts or omissions.",
    "(b) A prior, final determination by a court of competent jurisdiction of this state in any criminal proceedings or any proceeding in which the state, county, city and county, city, or other political subdivision was a party thereto on the merits of the legality of the activities of a taxpayer, or predecessor in interest of a taxpayer, shall be required in order for subdivision (a) to apply and shall be binding upon the Franchise Tax Board and the State Board of Equalization.",
    "(c) (1) Except as provided in paragraphs (2) and (3), this section shall be applied with respect to taxable years that have not been closed by a statute of limitations, res judicata, or otherwise as of September 14, 1982.",
    "(2) The amendments made to this section by Chapter 962 of the Statutes of 1984 shall be applied with respect to taxable years that have not been closed by a statute of limitations, res judicata, or otherwise as of January 1, 1985.",
    "(3) The amendments made to this section by Chapter 454 of the Statutes of 2011 shall be applied with respect to taxable years that have not been closed by a statute of limitations, res judicata, or otherwise as of the effective date of that act."]
  -- CA:17274@RTC17274.199998731
  | .tax17274 =>
    ["(a) Notwithstanding any other provisions in this part to the contrary, no deduction shall be allowed for interest, taxes, depreciation, or amortization paid or incurred in the taxable year with respect to substandard housing located in this state, except as provided in subdivision (e).",
    "(b) “Substandard housing” means occupied dwellings from which the taxpayer derives rental income or unoccupied or abandoned dwellings for which both of the following apply:",
    "(1) Either of the following occurs:",
    "(A) For occupied dwellings from which the taxpayer derives rental income, a state or local government regulatory agency has determined that the housing violates state law or local codes dealing with health, safety, or building.",
    "(B) For dwellings that are unoccupied or abandoned for at least 90 days, a state or local government regulatory agency has cited the housing for conditions that constitute a serious violation of state law or local codes dealing with health, safety, or building, and that constitute a threat to public health and safety.",
    "(2) Either of the following occurs:",
    "(A) After written notice of violation by the regulatory agency, specifying the applicability of this section, the housing has not been brought to a condition of compliance within six months after the date of the notice or the time prescribed in the notice, whichever period is later.",
    "(B) Good faith efforts for compliance have not been commenced, as determined by the regulatory agency.",
    "“Substandard housing” also means employee housing that has not, within 30 days of the date of the written notice of violation or the date for compliance prescribed in the written notice of violation, been brought into compliance with the conditions stated in the written notice of violation of the Employee Housing Act (Part 1 (commencing with Section 17000) of Division 13 of the Health and Safety Code) issued by the enforcement agency that specifies the application of this section. The regulatory agency may, for good cause shown, extend the compliance date prescribed in a violation notice.",
    "(c) (1) When the period specified in paragraph (2) of subdivision (b) has expired without compliance, the regulatory agency shall mail to the taxpayer a notice of noncompliance. The notice of noncompliance shall be in a form and shall include information prescribed by the Franchise Tax Board, shall be mailed by certified mail to the taxpayer at the taxpayer’s last known address, and shall advise the taxpayer of (A) an intent to notify the Franchise Tax Board of the noncompliance within 10 days unless an appeal is filed, (B) where an appeal may be filed, and (C) a general description of the tax consequences of the filing with the Franchise Tax Board. Appeals shall be made to the same body and in the same manner as appeals from other actions of the regulatory agency. If no appeal is made within 10 days or if after disposition of the appeal the regulatory agency is sustained, the regulatory agency shall notify, in writing, the Franchise Tax Board of the noncompliance.",
    "(2) The notice of noncompliance shall contain the legal description or the lot and block numbers of the real property, the assessor’s parcel number, and the name of the owner of record as shown on the latest equalized assessment roll. In addition, the regulatory agency shall, at the same time as notification of the notice of noncompliance is sent to the Franchise Tax Board, record a copy of the notice of noncompliance in the office of the recorder for the county in which the substandard housing is located that includes a statement of tax consequences that may be determined by the Franchise Tax Board. However, the failure to record a notice with the county recorder does not relieve the liability of any taxpayer nor does it create any liability on the part of the regulatory agency.",
    "(3) The regulatory agency may charge the taxpayer a fee in an amount not to exceed the regulatory agency’s costs incurred in recording any notice of noncompliance or issuing any release of that notice. The notice of compliance shall be recorded and shall serve to expunge the notice of noncompliance. The notice of compliance shall contain the same recording information required for the notice of noncompliance. No deduction by the taxpayer, or any other taxpayer who obtains title to the property subsequent to the recordation of the notice of noncompliance, shall be allowed for the items provided in subdivision (a) from the date of the notice of noncompliance until the date the regulatory agency determines that the substandard housing has been brought to a condition of compliance. The regulatory agency shall mail to the Franchise Tax Board and the taxpayer a notice of compliance, which notice shall be in the form and include the information prescribed by the Franchise Tax Board. In the event the period of noncompliance does not cover an entire taxable year, the deductions shall be denied at the rate of 1/12 for each full month during the period of noncompliance.",
    "(4) If the property is owned by more than one owner or if the recorded title is in the name of a fictitious owner, the notice requirements provided in subdivision (b) and this subdivision shall be satisfied for each owner if the notices are mailed to one owner or to the fictitious name owner at the address appearing on the latest available property tax bill. However, notices made pursuant to this subdivision do not relieve the regulatory agency from furnishing taxpayer identification information required to implement this section to the Franchise Tax Board.",
    "(d) For the purposes of this section, a notice of noncompliance shall not be mailed by the regulatory agency to the Franchise Tax Board if any of the following occur:",
    "(1) The housing was rendered substandard solely by reason of earthquake, flood, or other natural disaster except where the condition remains for more than three years after the disaster.",
    "(2) The owner of the substandard housing has secured financing to bring the housing into compliance with those laws or codes that have been violated, causing the housing to be classified as substandard, and has commenced repairs or other work necessary to bring the housing into compliance.",
    "(3) The owner of substandard housing that is not within the meaning of housing accommodation as defined by subdivision (d) of Section 35805 of the Health and Safety Code has done both of the following:",
    "(A) Attempted to secure financing to bring the housing into compliance with those laws or codes that have been violated, causing the housing to be classified as substandard.",
    "(B) Been denied that financing solely because the housing is located in a neighborhood or geographical area in which financial institutions do not provide financing for rehabilitation of any of that type of housing.",
    "(e) This section does not apply to deductions from income derived from property rendered substandard solely by reason of a change in applicable state or local housing standards unless the violations cause substantial danger to the occupants of the property, as determined by the regulatory agency which has served notice of violation pursuant to subdivision (b).",
    "(f) The owner of substandard housing found to be in noncompliance shall, upon total or partial divestiture of interest in the property, immediately notify the regulatory agency of the name and address of the person or persons to whom the property has been sold or otherwise transferred and the date of the sale or transference.",
    "(g) By July 1 of each year, the regulatory agency shall report to the appropriate legislative body of its jurisdiction all of the following information, for the preceding calendar year, regarding its activities to secure code enforcement, which shall be public information:",
    "(1) The number of written notices of violation issued for substandard housing under subdivision (b).",
    "(2) The number of violations complied with within the period prescribed in subdivision (b).",
    "(3) The number of notices of noncompliance issued pursuant to subdivision (c).",
    "(4) The number of appeals from those notices pursuant to subdivision (c).",
    "(5) The number of successful appeals by owners.",
    "(6) The number of notices of noncompliance mailed to the Franchise Tax Board pursuant to subdivision (c).",
    "(7) The number of cases in which a notice of noncompliance was not sent pursuant to subdivision (d).",
    "(8) The number of extensions for compliance granted pursuant to subdivision (b) and the mean average length of the extensions.",
    "(9) The mean average length of time from the issuance of a notice of violation to the mailing of a notice of noncompliance to the Franchise Tax Board where the notice is actually sent to the Franchise Tax Board.",
    "(10) The number of cases where compliance is achieved after a notice of noncompliance has been mailed to the Franchise Tax Board.",
    "(11) The number of instances of disallowance of tax deductions by the Franchise Tax Board resulting from referrals made by the regulatory agency. This information may be filed in a supplemental report in succeeding years as it becomes available.",
    "(h) The provisions of this section relating to substandard housing consisting of abandoned or unoccupied dwellings do not apply to any lender engaging in a “federally related transaction,” as defined in Section 11302 of the Business and Professions Code, who acquires title through judicial or nonjudicial foreclosure, or accepts a deed in lieu of foreclosure. The exception provided in this subdivision covers only substandard housing consisting of abandoned or unoccupied dwellings involved in the federally related transaction."]
  -- CA:24436.5@RTC24436.5.2000862168
  | .tax24436z5 =>
    ["(a) No deduction shall be allowed for interest, depreciation, taxes, or amortization paid or incurred in the taxable year under Section 24343, 24344, 24345, or 24349, with respect to substandard housing located in this state, except as provided in subdivision (e).",
    "(b) “Substandard housing” means occupied dwellings from which the taxpayer derives rental income or unoccupied or abandoned dwellings for which both of the following apply:",
    "(1) Either of the following occurs:",
    "(A) For occupied dwellings from which the taxpayer derives rental income, a state or local government regulatory agency has determined that the housing violates state law or local codes dealing with health, safety, or building.",
    "(B) For dwellings that are unoccupied or abandoned for at least 90 days, a state or local government regulatory agency has cited the housing for conditions that constitute a serious violation of state law or local codes dealing with health, safety, or building, and that constitute a threat to public health and safety.",
    "(2) Either of the following occurs:",
    "(A) After written notice of violation by the regulatory agency, specifying the applicability of this section, the housing has not been repaired or brought to a condition of compliance within six months after the date of the notice or the time prescribed in the notice, whichever period is later.",
    "(B) Good faith efforts for compliance have not been commenced, as determined by the regulatory agency.",
    "“Substandard housing” also means employee housing that has not, within 30 days of the date of the written notice of violation or the date for compliance prescribed in the written notice of violation, been brought into compliance with the conditions stated in the written notice of violation of the Employee Housing Act (Part 1 (commencing with Section 17000) of Division 13 of the Health and Safety Code) issued by the enforcement agency that specifies the application of this section. The regulatory agency may, for good cause shown, extend the compliance date prescribed in a violation notice.",
    "(c) (1) When the period specified in paragraph (2) of subdivision (b) has expired without compliance, the government regulatory agency shall mail to the taxpayer a notice of noncompliance. The notice of noncompliance shall be in a form and shall include information prescribed by the Franchise Tax Board, shall be mailed by certified mail to the taxpayer at his or her last known address, and shall advise the taxpayer of (A) an intent to notify the Franchise Tax Board of the noncompliance within 10 days unless an appeal is filed, (B) where an appeal may be filed, and (C) a general description of the tax consequences of that filing with the Franchise Tax Board. Appeals shall be made to the same body and in the same manner as appeals from other actions of the regulatory agency. If no appeal is made within 10 days or if after disposition of the appeal the regulatory agency is sustained, the regulatory agency shall notify, in writing, the Franchise Tax Board of the noncompliance.",
    "(2) The notice of noncompliance shall contain the legal description or the lot and block numbers of the real property, the assessor’s parcel number, and the name of the owner of record as shown on the latest equalized assessment roll. In addition, the regulatory agency shall, at the same time as notification of the notice of noncompliance is sent to the Franchise Tax Board, record a copy of the notice of noncompliance in the office of the recorder for the county in which the substandard housing is located that includes a statement of tax consequences that may be determined by the Franchise Tax Board. However, the failure to record a notice with the county recorder does not relieve the liability of any taxpayer nor does it create any liability on the part of the regulatory agency.",
    "(3) The regulatory agency may charge the taxpayer a fee in an amount not to exceed the regulatory agency’s costs incurred in recording any notice of noncompliance or issuing any release of that notice. The notice of compliance shall be recorded and shall serve to expunge the notice of noncompliance. The notice of compliance shall contain the same recording information required for the notice of noncompliance. No deduction by the taxpayer, or any other taxpayer who obtains title to the property subsequent to the recordation of the notice of noncompliance, shall be allowed for the items provided in subdivision (a) from the date of the notice of noncompliance until the date the regulatory agency determines that the substandard housing has been brought to a condition of compliance. The regulatory agency shall mail to the Franchise Tax Board and the taxpayer a notice of compliance, which notice shall be in the form and include the information prescribed by the Franchise Tax Board. In the event the period of noncompliance does not cover an entire taxable year, the deductions shall be denied at the rate of1/12 for each full month during the period of noncompliance.",
    "(4) If the property is owned by more than one owner or the recorded title is in the name of a fictitious owner, the notice requirements provided in subdivision (b) and this subdivision shall be satisfied for each owner if the notices are mailed to one owner or to the fictitious name owner at the address appearing on the latest available property tax bill. However, notices made pursuant to this subdivision shall not relieve the regulatory agency from furnishing taxpayer identification information required to implement this section to the Franchise Tax Board.",
    "(d) For the purposes of this section, a notice of noncompliance shall not be mailed by the regulatory agency to the Franchise Tax Board if any of the following occur:",
    "(1) The housing was rendered substandard solely by reason of earthquake, flood or other natural disaster except where the condition remains for more than three years after the disaster.",
    "(2) The owner of the substandard housing has secured financing to bring the housing into compliance with those laws or codes that have been violated, causing the housing to be classified as substandard, and has commenced repairs or other work necessary to bring the housing into compliance.",
    "(3) The owner of substandard housing that is not within the meaning of housing accommodation, as defined in subdivision (d) of Section 35805 of the Health and Safety Code, has done both of the following:",
    "(A) Attempted to secure financing to bring the housing into compliance with those laws or codes that have been violated, causing the housing to be classified as substandard.",
    "(B) Been denied that financing solely because the housing is located in a neighborhood or geographical area in which financial institutions do not provide financing for rehabilitation of any of that type of housing.",
    "(e) The provisions of this section do not apply to deductions from income derived from property rendered substandard solely by reason of a change in applicable state or local housing standards unless those violations cause substantial danger to the occupants of the property, as determined by the regulatory agency which has served notice of violation pursuant to subdivision (b).",
    "(f) The owner of substandard housing found to be in noncompliance shall, upon total or partial divestiture of interest in the property, immediately notify the regulatory agency of the name and address of the person or persons to whom the property has been sold or otherwise transferred and the date of the sale or transference.",
    "(g) By July 1 of each year, the regulatory agency shall report to the appropriate legislative body of its jurisdiction all of the following information, for the preceding calendar year, regarding its activities to secure code enforcement, which shall be public information:",
    "(1) The number of written notices of violation issued for substandard housing under subdivision (b).",
    "(2) The number of violations complied with within the period prescribed in subdivision (b).",
    "(3) The number of notices of noncompliance issued pursuant to subdivision (c).",
    "(4) The number of appeals from those notices pursuant to subdivision (c).",
    "(5) The number of successful appeals by owners.",
    "(6) The number of notices of noncompliance mailed to the Franchise Tax Board pursuant to subdivision (c).",
    "(7) The number of cases in which a notice of noncompliance was not sent pursuant to the provisions of subdivision (d).",
    "(8) The number of extensions for compliance granted pursuant to subdivision (b) and the mean average length of the extensions.",
    "(9) The mean average length of time from the issuance of a notice of violation to the mailing of a notice of noncompliance to the Franchise Tax Board where the notice is actually sent to the Franchise Tax Board.",
    "(10) The number of cases where compliance is achieved after a notice of noncompliance has been mailed to the Franchise Tax Board.",
    "(11) The number of instances of disallowance of tax deductions by the Franchise Tax Board resulting from referrals made by the regulatory agency. This information may be filed in a supplemental report in succeeding years as it becomes available.",
    "(h) The provisions of this section relating to substandard housing consisting of abandoned or unoccupied dwellings do not apply to any lender engaging in a “federally related transaction,” as defined in Section 11302 of the Business and Professions Code, who acquires title through judicial or nonjudicial foreclosure, or accepts a deed in lieu of foreclosure. The exception provided in this subdivision covers only substandard housing consisting of abandoned or unoccupied dwellings involved in the federally related transaction."]
  -- CA:24440@RTC24440.2025231102
  | .tax24440 =>
    ["(a) Section 280C(b) of the Internal Revenue Code, relating to credit for qualified clinical testing expenses for certain drugs, shall apply, except as otherwise provided.",
    "(b) (1) Section 280C(c) of the Internal Revenue Code, relating to credit for increasing research activities, shall apply, except as otherwise provided.",
    "(2) The amendments made by Section 13206(d)(2)(A) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 280C(c) of the Internal Revenue Code, relating to credit for increasing research activities, shall not apply, except as otherwise provided.",
    "(3) Section 280C(c)(2)(B) of the Internal Revenue Code, as enacted pursuant to Section 13206(d)(2)(A) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97), is modified to refer to Section 23151, 23186, or 23802 in lieu of Section 11(b) of the Internal Revenue Code."]
  -- CA:24442@RTC24442.19851461114
  | .tax24442 =>
    ["In the case of the demolition of any structure—",
    "(1) No deduction otherwise allowable under this part shall be allowed to the owner or lessee of such structure for—",
    "(A) Any amount expended for such demolition, or",
    "(B) Any loss sustained on account of such demolition; and",
    "(2) Amounts described in paragraph (1) shall be treated as property chargeable to capital account with respect to the land on which the demolished structure was located."]
  -- CA:17299.9@RTC17299.9.19933110
  | .tax17299z9 =>
    ["(a) Notwithstanding any other provisions in this part, in the case of a taxpayer who owns real property and has either failed to provide information required pursuant to Section 18642, or has provided information which is either false, misleading, or incomplete in the information return required pursuant to Section 18642, no deduction shall be allowed for interest, taxes, depreciation, or amortization paid or incurred with respect to that real property, as provided in subdivision (b).",
    "(b) No deduction shall be allowed for the items provided in subdivision (a) from 60 days after the due date for filing the information return required pursuant to Section 18642 until the date the Franchise Tax Board determines that all provisions of Section 18642 have been complied with.",
    "(c) In the event the period of noncompliance does not cover an entire taxable year, the deductions shall be denied at the rate of one-twelfth for each full month during the period of noncompliance."]
  -- CA:24448@RTC24448.2000862171
  | .tax24448 =>
    ["(a) Notwithstanding any other provisions in this part, in the case of a taxpayer who owns real property and has either failed to provide the information required pursuant to Section 18642 or has provided information which is either false, misleading, or incomplete in the information return required pursuant to Section 18642, no deduction for interest, taxes, depreciation, or amortization under Section 24343, 24344, 24345, 24349, or 24354.2 shall be allowed which relate to that real property, as provided in subdivision (b).",
    "(b) No deduction shall be allowed for the items provided in subdivision (a) from 60 days after the due date for filing the information return required pursuant to Section 18642 until the date the Franchise Tax Board determines that all provisions of Section 18642 have been complied with.",
    "(c) In the event the period of noncompliance does not cover an entire taxable year, the deductions shall be denied at the rate of one-twelfth for each full month during the period of noncompliance."]
  -- CA:25101@RTC25101.1982466104
  | .tax25101 =>
    ["When the income of a taxpayer subject to the tax imposed under this part is derived from or attributable to sources both within and without the state the tax shall be measured by the net income derived from or attributable to sources within this state in accordance with the provisions of Article 2 (commencing with Section 25120). However, any method of apportionment shall take into account as income derived from or attributable to sources without the state, income derived from or attributable to transportation by sea or air without the state, whether or not the transportation is located in or subject to the jurisdiction of any other state, the United States or any foreign country.",
    "If the Franchise Tax Board reapportions net income upon its examination of any return, it shall, upon the written request of the taxpayer, disclose to it the basis upon which its reapportionment has been made."]
  -- CA:25101.3@RTC25101.3.2000862214
  | .tax25101z3 =>
    ["The property factor as it relates to the aircraft of an air carrier or foreign air carrier, as defined in Section 1150, or the operator of an air taxi, as defined in Section 1154, shall be allocated on the basis of a formula consisting of time and arrivals and departures as follows:",
    "(a) The time in state is the proportionate amount of time, both in the air and on the ground, that certificated aircraft have spent within the state during the taxable year as compared to the total time everywhere during the taxable year. This factor shall be multiplied by 75 percent.",
    "(b) Arrivals and departures is the number of arrivals in and departures from airports within the state of certificated aircraft during the taxable year as compared to the total number of arrivals in and departures from airports both within this state and elsewhere during the taxable year. This factor shall be multiplied by 25 percent.",
    "(c) The time in state factor shall be added to the arrivals and departures factor.",
    "(d) The figure produced by application of subdivision (c) equals the allocation to be applied to the original cost of property owned or rented by the taxpayer determined under the provisions of Section 25130.",
    "(e) If annual statistics for the taxpayer’s taxable year are not available, statistics for representative periods designated by the Franchise Tax Board shall be used provided that permission to do so has been granted to the taxpayer by the Franchise Tax Board."]
  -- CA:25106.5@RTC25106.5.19882587
  | .tax25106z5 =>
    ["(a) The Franchise Tax Board may adopt regulations necessary to ensure that the tax liability or net income of any taxpayer whose income derived from or attributable to sources within this state which is required to be determined by a combined report pursuant to Section 25101 or 25110 of this chapter, and of each entity included in the combined report, both during and after the period of inclusion in the combined report is properly reported , determined, computed, assessed, collected, or adjusted.",
    "(b) Notwithstanding subdivision (a), the Franchise Tax Board shall not adopt regulations under the authority of this section which shall in any manner determine, prescribe, or otherwise affect (1) the inclusion or exclusion in the combined report of those entities whose income and apportionment factors are to be taken into account pursuant to Sections 25101 and 25110 of this chapter, or (2) after the period of inclusion, cause the income or expenses of an entity which is excluded from a combined report pursuant to Sections 25101 and 25110 of this part to be included in a combined report."]
  -- CA:25107@RTC25107.19891352155
  | .tax25107 =>
    ["(a) For the purposes of allocation and apportionment of income under Sections 25101 and 25121, an international banking facility maintained by a bank within California shall be considered doing business without the state. Intangible personal property and sales reflected on the segregated books and records recognized by the Board of Governors of the Federal Reserve System as attributable to the international banking facility shall be attributed to that international banking facility in determining the property, payroll, and sales factors of the bank.",
    "(b) As used in this section, “bank” means a commercial bank, the principal office of which is located in this state and which is incorporated and doing business under the laws of the United States or of this state, a United States branch or agency of a foreign bank, an Edge corporation organized under Section 25 (a) of the Federal Reserve Act, 12 United States Code 611-631, or an Agreement corporation having an agreement or undertaking with the Board of Governors of the Federal Reserve System under Section 25 of the Federal Reserve Act, 12 United States Code 601-604 (a)."]
  -- CA:25120@RTC25120.20091710
  | .tax25120 =>
    ["As used in Sections 25120 to 25139, inclusive, which shall hereafter be referred to as “this act,” unless the context otherwise requires:",
    "(a) “Business income” means income arising from transactions and activity in the regular course of the taxpayer’s trade or business and includes income from tangible and intangible property if the acquisition, management, and disposition of the property constitute integral parts of the taxpayer’s regular trade or business operations.",
    "(b) “Commercial domicile” means the principal place from which the trade or business of the taxpayer is directed or managed.",
    "(c) “Compensation” means wages, salaries, commissions and any other form of remuneration paid to employees for personal services.",
    "(d) “Nonbusiness income” means all income other than business income.",
    "(e) For taxable years beginning before January 1, 2011, “sales” means all gross receipts of the taxpayer not allocated under Sections 25123 to 25127, inclusive.",
    "(f) For taxable years beginning on or after January 1, 2011:",
    "(1) “Sales” means all gross receipts of the taxpayer not allocated under Sections 25123 to 25127, inclusive.",
    "(2) “Gross receipts” means the gross amounts realized (the sum of money and the fair market value of other property or services received) on the sale or exchange of property, the performance of services, or the use of property or capital (including rents, royalties, interest, and dividends) in a transaction that produces business income, in which the income, gain, or loss is recognized (or would be recognized if the transaction were in the United States) under the Internal Revenue Code, as applicable for purposes of this part. Amounts realized on the sale or exchange of property shall not be reduced by the cost of goods sold or the basis of property sold. Gross receipts, even if business income, shall not include the following items:",
    "(A) Repayment, maturity, or redemption of the principal of a loan, bond, mutual fund, certificate of deposit, or similar marketable instrument.",
    "(B) The principal amount received under a repurchase agreement or other transaction properly characterized as a loan.",
    "(C) Proceeds from issuance of the taxpayer’s own stock or from sale of treasury stock.",
    "(D) Damages and other amounts received as the result of litigation.",
    "(E) Property acquired by an agent on behalf of another.",
    "(F) Tax refunds and other tax benefit recoveries.",
    "(G) Pension reversions.",
    "(H) Contributions to capital (except for sales of securities by securities dealers).",
    "(I) Income from discharge of indebtedness.",
    "(J) Amounts realized from exchanges of inventory that are not recognized under the Internal Revenue Code.",
    "(K) Amounts received from transactions in intangible assets held in connection with a treasury function of the taxpayer’s unitary business and the gross receipts and overall net gains from the maturity, redemption, sale, exchange, or other disposition of those intangible assets. For purposes of this subparagraph, “treasury function” means the pooling, management, and investment of intangible assets for the purpose of satisfying the cash flow needs of the taxpayer’s trade or business, such as providing liquidity for a taxpayer’s business cycle, providing a reserve for business contingencies, and business acquisitions, and also includes the use of futures contracts and options contracts to hedge foreign currency fluctuations. A taxpayer principally engaged in the trade or business of purchasing and selling intangible assets of the type typically held in a taxpayer’s treasury function, such as a registered broker-dealer, is not performing a treasury function, for purposes of this subparagraph, with respect to income so produced.",
    "(L) Amounts received from hedging transactions involving intangible assets. A “hedging transaction” means a transaction related to the taxpayer’s trading function involving futures and options transactions for the purpose of hedging price risk of the products or commodities consumed, produced, or sold by the taxpayer.",
    "(3) Exclusion of an item from the definition of “gross receipts” shall not be determinative of its character as business or nonbusiness income.",
    "(4) The changes to this section by the act adding this sentence pertaining to taxable years beginning before January 1, 2011, constitute clarifying, nonsubstantive changes.",
    "(g) “State” means any state of the United States, the District of Columbia, the Commonwealth of Puerto Rico, any territory or possession of the United States, and any foreign country or political subdivision thereof."]
  -- CA:25124@RTC25124.2000862221
  | .tax25124 =>
    ["(a) Net rents and royalties from real property located in this state are allocable to this state.",
    "(b) Net rent and royalties from tangible personal property are allocable to this state:",
    "(1) If and to the extent that the property is utilized in this state, or",
    "(2) In their entirety if the taxpayer’s commercial domicile is in this state and the taxpayer is not organized under the laws of or taxable in the state in which the property is utilized.",
    "(c) The extent of utilization of tangible personal property in a state is determined by multiplying the rents and royalties by a fraction, the numerator of which is the number of days of physical location of the property in the state during the rental or royalty period in the taxable year and the denominator of which is the number of days of physical location of the property everywhere during all rental or royalty periods in the taxable year. If the physical location of the property during the rental or royalty period is unknown or unascertainable by the taxpayer, tangible personal property is utilized in the state in which the property was located at the time the rental or royalty payer obtained possession."]
  -- CA:25125@RTC25125.198811702
  | .tax25125 =>
    ["(a) Capital gains and losses from sales of real property located in this state are allocable to this state.",
    "(b) Capital gains and losses from sales of tangible personal property are allocable to this state if:",
    "(1) The property had a situs in this state at the time of the sale, or",
    "(2) The taxpayer’s commercial domicile is in this state and the taxpayer is not taxable in the state in which the property had a situs.",
    "(c) Except in the case of the sale of a partnership interest, capital gains and losses from sales of intangible personal property are allocable to this state if the taxpayer’s commercial domicile is in this state.",
    "(d) Gain or loss on the sale of a partnership interest is allocable to this state in the ratio of the original cost of partnership tangible property in the state to the original cost of partnership tangible property everywhere, determined at the time of the sale. In the event that more than 50 percent of the value of partnership’s assets consist of intangibles, gain or loss from the sale of the partnership interest is allocated to this state in accordance with the sales factor of the partnership for its first full tax period immediately preceding the tax period of the partnership during which the partnership interest was sold."]
  -- CA:25127@RTC25127.19662
  | .tax25127 =>
    ["(a) Patent and copyright royalties are allocable to this state:",
    "(1) If and to the extent that the patent or copyright is utilized by the payor in this state, or",
    "(2) If and to the extent that the patent or copyright is utilized by the payor in a state in which the taxpayer is not taxable and the taxpayer’s commercial domicile is in this state.",
    "(b) A patent is utilized in a state to the extent that it is employed in production, fabrication, manufacturing, or other processing in the state or to the extent that a patented product is produced in the state. If the basis of receipts from patent royalties does not permit allocation to states or if the accounting procedures do not reflect states of utilization, the patent is utilized in the state in which the taxpayer’s commercial domicile is located.",
    "(c) A copyright is utilized in a state to the extent that printing or other publication originates in the state. If the basis of receipts from copyright royalties does not permit allocation to states or if the accounting procedures do not reflect states of utilization, the copyright is utilized in the state in which the taxpayer’s commercial domicile is located."]
  -- CA:25128@RTC25128.20251722
  | .tax25128 =>
    ["(a) Notwithstanding Section 38006, for taxable years beginning before January 1, 2013, all business income shall be apportioned to this state by multiplying the business income by a fraction, the numerator of which is the property factor plus the payroll factor plus twice the sales factor, and the denominator of which is four, except as provided in subdivision (b) or (c).",
    "(b) If an apportioning trade or business derives more than 50 percent of its “gross business receipts” from conducting one or more qualified business activities, all business income of the apportioning trade or business shall be apportioned to this state by multiplying business income by a fraction, the numerator of which is the property factor plus the payroll factor plus the sales factor, and the denominator of which is three.",
    "(c) For purposes of this section, a “qualified business activity” means the following:",
    "(1) For taxable years beginning before January 1, 2025:",
    "(A) An agricultural business activity.",
    "(B) An extractive business activity.",
    "(C) A savings and loan activity.",
    "(D) A banking or financial business activity.",
    "(2) For taxable years beginning on or after January 1, 2025:",
    "(A) An agricultural business activity.",
    "(B) An extractive business activity.",
    "(d) For purposes of this section:",
    "(1) “Gross business receipts” means gross receipts described in subdivision (e) or (f) of Section 25120, other than gross receipts from sales or other transactions within an apportioning trade or business between members of a group of corporations whose income and apportionment factors are required to be included in a combined report under Section 25101, limited, if applicable, by Section 25110, whether or not the receipts are excluded from the sales factor by operation of Section 25137.",
    "(2) “Agricultural business activity” means activities relating to any stock, dairy, poultry, fruit, furbearing animal, or truck farm, plantation, ranch, nursery, or range. “Agricultural business activity” also includes activities relating to cultivating the soil or raising or harvesting any agricultural or horticultural commodity, including, but not limited to, the raising, shearing, feeding, caring for, training, or management of animals on a farm as well as the handling, drying, packing, grading, or storing on a farm any agricultural or horticultural commodity in its unmanufactured state, but only if the owner, tenant, or operator of the farm regularly produces more than one-half of the commodity so treated.",
    "(3) “Extractive business activity” means activities relating to the production, refining, or processing of oil, natural gas, or mineral ore.",
    "(4) “Savings and loan activity” means any activities performed by savings and loan associations or savings banks that have been chartered by federal or state law.",
    "(5) “Banking or financial business activity” means activities attributable to dealings in money or moneyed capital in substantial competition with the business of national banks.",
    "(6) “Apportioning trade or business” means a distinct trade or business whose business income is required to be apportioned under Sections 25101 and 25120, limited, if applicable, by Section 25110, using the same denominator for each of the applicable payroll, property, and sales factors.",
    "(7) Paragraph (4) of subdivision (c) shall apply only if the Franchise Tax Board adopts the Proposed Multistate Tax Commission Formula for the Uniform Apportionment of Net Income from Financial Institutions, or its substantial equivalent, and shall become operative upon the same operative date as the adopted formula.",
    "(8) In any case where the income and apportionment factors of two or more savings associations or corporations are required to be included in a combined report under Section 25101, limited, if applicable, by Section 25110, both of the following shall apply:",
    "(A) The application of the more than 50 percent test of subdivision (b) shall be made with respect to the “gross business receipts” of the entire apportioning trade or business of the group.",
    "(B) The entire business income of the group shall be apportioned in accordance with either subdivision (a) or (b), or Section 25128.7, as applicable."]
  -- CA:25128.9@RTC25128.9.20243441
  | .tax25128z9 =>
    ["(a) The Legislature finds and declares all of the following:",
    "(1) In 1966, the California Legislature enacted the Uniform Division of Income for Tax Purposes Act under Sections 25120 through 25139, inclusive, of the Revenue and Taxation Code.",
    "(2) That act provides for the allocation and apportionment of income of taxpayer having income from business activities which is taxable both within and without the state.",
    "(3) On April 28, 2006, the Franchise Tax Board issued Franchise Tax Board Legal Ruling 2006-1 (the Legal Ruling), regarding the treatment of apportionment factors attributable to income exempt from income tax under the Corporation Tax Law.",
    "(4) It is the intent of the Legislature that the Legal Ruling shall apply with respect to apportionment factors attributable to the income of taxpayers subject to tax under the Corporation Tax Law.",
    "(5) It is the intent of the Legislature that this section does not constitute a change in, but is declaratory of, existing law.",
    "(6) It is the intent of the Legislature that the clarification in this section apply to any apportionment formula currently and formerly allowed under this article.",
    "(b) (1) A transaction or activity, to the extent that it generates income or loss not included in “net income,” as defined in Section 24341, subject to apportionment, shall be excluded from the apportionment formulas under this part, including Sections 25128, 25128.7, and 25141, and former Section 25128.5.",
    "(2) For the purposes of this section, “not included in ‘net income,’” means income from transactions and activities that is not included in net income subject to apportionment for any reason, including, but not limited to, exclusion, deduction, exemption, elimination, or nonrecognition.",
    "(c) (1) The Franchise Tax Board may adopt regulations that are necessary or appropriate to carry out the purpose of this section, which is to prevent inclusion within the apportionment formula of transactions and activities that give rise to income that is not subject to apportionment.",
    "(2) The Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code) shall not apply to any regulation, standard, criterion, procedure, determination, rule, notice, guideline, or any other guidance established or issued by the Franchise Tax Board pursuant to this section.",
    "(d) This section shall apply to taxable years beginning before, on, or after the effective date of the act adding this section."]
  -- CA:25133@RTC25133.19662
  | .tax25133 =>
    ["Compensation is paid in this state if:",
    "(a) The individual’s service is performed entirely within the state; or",
    "(b) The individual’s service is performed both within and without the state, but the service performed without the state is incidental to the individual’s service within the state; or",
    "(c) Some of the service is performed in the state and (1) the base of operations or, if there is no base of operations, the place from which the service is directed or controlled is in the state, or (2) the base of operations or the place from which the service is directed or controlled is not in any state in which some part of the service is performed, but the individual’s residence is in this state."]
  -- CA:25135@RTC25135.20091712
  | .tax25135 =>
    ["(a) Sales of tangible personal property are in this state if:",
    "(1) The property is delivered or shipped to a purchaser, other than the United States government, within this state regardless of the f.o.b. point or other conditions of the sale.",
    "(2) The property is shipped from an office, store, warehouse, factory, or other place of storage in this state and (A) the purchaser is the United States government or (B) the taxpayer is not taxable in the state of the purchaser.",
    "(b) For taxable years beginning on or after January 1, 2011, for purposes of determining whether sales are in this state and included in the numerator of the sales factor, all sales of the combined reporting group properly assigned to this state under this section shall be included in the sales factor numerator for this state regardless of whether the member of the combined reporting group making the sale is subject to the taxes imposed under Chapter 2 (commencing with Section 23101) or Chapter 3 (commencing with Section 23501) of this part. All sales not assigned to this state pursuant to subdivision (a) shall not be included in the sales factor numerator for this state if a member of the combined reporting group of the taxpayer is taxable in the state of the purchaser.",
    "(c) The Franchise Tax Board may prescribe regulations as necessary or appropriate to carry out the purposes of this section."]
  -- CA:25136@RTC25136.20128
  | .tax25136 =>
    ["(a) Notwithstanding Section 38006, for taxable years beginning on or after January 1, 2013, sales, other than sales of tangible personal property, are in this state if:",
    "(1) Sales from services are in this state to the extent the purchaser of the service received the benefit of the services in this state.",
    "(2) Sales from intangible property are in this state to the extent the property is used in this state. In the case of marketable securities, sales are in this state if the customer is in this state.",
    "(3) Sales from the sale, lease, rental, or licensing of real property are in this state if the real property is located in this state.",
    "(4) Sales from the rental, lease, or licensing of tangible personal property are in this state if the property is located in this state.",
    "(b) The Franchise Tax Board may prescribe regulations as necessary or appropriate to carry out the purposes of this section."]
  -- CA:25136.1@RTC25136.1.20129
  | .tax25136z1 =>
    ["(a) For taxable years beginning on or after January 1, 2013, a qualified taxpayer that apportions its business income under Section 25128.7 shall apply the following provisions:",
    "(1) Notwithstanding Section 25137, qualified sales assigned to this state shall be equal to 50 percent of the amount of qualified sales that would be assigned to this state pursuant to Section 25136 but for the application of this section. The remaining 50 percent shall not be assigned to this state.",
    "(2) All other sales shall be assigned pursuant to Section 25136.",
    "(b) For purposes of this section:",
    "(1) “Qualified taxpayer” means a member, as defined in paragraph (10) of subdivision (b) of Section 25106.5 of Title 18 of the California Code of Regulations as in effect on the effective date of the act adding this section, of a combined reporting group that is also a qualified group.",
    "(2) “Qualified group” means a combined reporting group, as defined in paragraph (3) of subdivision (b) of Section 25106.5 of Title 18 of the California Code of Regulations, as in effect on the effective date of the act adding this section, that satisfies the following conditions:",
    "(A) Has satisfied the minimum investment requirement for the taxable year.",
    "(B) For the combined reporting group’s taxable year beginning in calendar year 2006, the combined reporting group derived more than 50 percent of its United States network gross business receipts from the operation of one or more cable systems.",
    "(C) For purposes of satisfying the requirements of subparagraph (B), the following rules shall apply:",
    "(i) If a member of the combined reporting group for the taxable year was not a member of the same combined reporting group for the taxable year beginning in calendar year 2006, the gross business receipts of that nonincluded member shall be included in determining the combined reporting group’s gross business receipts for its taxable year beginning in calendar year 2006 as if the nonincluded member were a member of the combined reporting group for the taxable year beginning in calendar year 2006.",
    "(ii) The gross business receipts shall include the gross business receipts of a qualified partnership, but only to the extent of a member’s interest in the partnership.",
    "(3) “Cable system” and “network” shall have the same meaning as defined in Section 5830 of the Public Utilities Code, as in effect on the effective date of the act adding this section. “Network services” means video, cable, voice, or data services.",
    "(4) “Gross business receipts” means gross receipts as defined in paragraph (2) of subdivision (f) of Section 25120 (other than gross receipts from sales or other transactions between or among members of a combined reporting group, limited, if applicable, by Section 25110).",
    "(5) “Minimum investment requirement” means qualified expenditures of not less than two hundred fifty million dollars ($250,000,000) by a combined reporting group during the calendar year that includes the beginning of the taxable year.",
    "(6) “Qualified expenditures” means any combination of expenditures attributable to this state for tangible property, payroll, services, franchise fees, or any intangible property distribution or other rights, paid or incurred by or on behalf of a member of a combined reporting group.",
    "(A) An expenditure for other than tangible property shall be attributable to this state if the member of the combined reporting group received the benefit of the purchase or expenditure in this state.",
    "(B) A purchase of or expenditure for tangible property shall be attributable to this state if the property is placed in service in this state.",
    "(C) Qualified expenditures shall include expenditures by a combined reporting group for property or services purchased, used, or rendered by independent contractors in this state.",
    "(D) Qualified expenditures shall also include expenditures by a qualified partnership, but only to the extent of the member’s interest in the partnership.",
    "(7) “Qualified partnership” means a partnership if the partnership’s income and apportionment factors are included in the income and apportionment factors of a member of the combined reporting group, but only to the extent of the member’s interest in the partnership.",
    "(8) “Qualified sales” means gross business receipts from the provision of any network services, other than gross business receipts from the sale or rental of customer premises equipment. “Qualified sales” shall include qualified sales by a qualified partnership, but only to the extent of a member’s interest in the partnership.",
    "(c) The rules in this section with respect to qualified sales by a qualified partnership are intended to be consistent with the rules for partnerships under paragraph (3) of subdivision (f) of Section 25137-1 of Title 18 of the California Code of Regulations."]
  -- CA:25137@RTC25137.19662
  | .tax25137 =>
    ["If the allocation and apportionment provisions of this act do not fairly represent the extent of the taxpayer’s business activity in this state, the taxpayer may petition for or the Franchise Tax Board may require, in respect to all or any part of the taxpayer’s business activity, if reasonable:",
    "(a) Separate accounting;",
    "(b) The exclusion of any one or more of the factors;",
    "(c) The inclusion of one or more additional factors which will fairly represent the taxpayer’s business activity in this state; or",
    "(d) The employment of any other method to effectuate an equitable allocation and apportionment of the taxpayer’s income."]
  -- CA:25140@RTC25140.1966167
  | .tax25140 =>
    ["Accounting procedures shall be adopted which will separately reflect the revenues attributable to dividends received by corporations having commercial domiciles in this state.",
    "In view of pending litigation concerning the proper treatment of intercompany dividends, it is not intended by enactment of this act that any inference be drawn from it in such litigation."]
  -- CA:25141@RTC25141.2000862226
  | .tax25141 =>
    ["(a) For purposes of this section, the following definitions shall apply:",
    "(1) “Entity” means an individual, corporation, association, partnership, limited liability company, estate, trust, or any combination thereof.",
    "(2) “Person” means an individual or corporation.",
    "(3) “Professional athletic team” means any entity which has all of the following characteristics:",
    "(A) Employs concurrently during the taxable year five or more persons, who are compensated for being participating members of an athletic team engaging in public contests.",
    "(B) Is a member of a league composed of at least five entities which are engaged in the operation of an athletic team and which are located in this and other states or in other countries.",
    "(C) Has total minimum paid attendance in the aggregate for all contests wherever played during the taxable year of 40,000 persons.",
    "(D) Has minimum gross income in the taxable year of one hundred thousand dollars ($100,000).",
    "(b) For purposes of this chapter, a team shall be considered to have its operations based in the state or country in which the team derives its territorial rights under the rules of the league of which it is a member.",
    "(c) The business income of a professional athletic team derived directly or indirectly from its operations as a professional athletic team shall be allocated to this state pursuant to the following three-factor formula:",
    "(1) Computation of the property factor under Section 25129:",
    "(A) For a team that has its operations based in this state, the average value of all real and tangible personal property, wherever located, and owned or rented and used during the taxable year, shall be deemed to have been owned or rented and used in this state during the taxable year.",
    "(B) For a team that has its operations based outside of this state, the average value of all real and tangible personal property, wherever located, and owned or rented and used during the taxable year, shall be deemed to have been owned or rented and used outside this state during the taxable year.",
    "(2) Computation of the payroll factor under Section 25132:",
    "(A) For a team that has its operations based in this state, the total compensation paid everywhere during the taxable year shall be deemed to have been paid in this state during the taxable year.",
    "(B) For a team that has its operations based outside of this state, the total compensation paid everywhere during the taxable year shall be deemed to have been paid outside this state during the taxable year.",
    "(3) Computation of the sales factor under Section 25134:",
    "(A) For a team that has its operations based in this state, the total sales everywhere during the taxable year shall be deemed to have been made in this state during the taxable year.",
    "(B) For a team that has its operations based outside of this state, the total sales everywhere during the taxable year shall be deemed to have been made outside this state during the taxable year.",
    "(d) If any team that has its operations based in this state is required to allocate or apportion a part of its business income derived directly or indirectly from its operations as a professional athletic team to another state or country by the laws, regulations, or requirements of the other state or country and pays an income or franchise tax measured by income thereon as a result of the allocation or apportionment, then all of the following shall apply:",
    "(1) The business income of the team otherwise subject to this section shall be reduced for purposes of this section by the amount of the business income which is allocated or apportioned to and taxed by the other state or country.",
    "(2) This section shall not apply to any team in the same league that has its operations based in the other state or country, and the business income of any such team derived directly or indirectly from its operations as a professional athletic team shall be allocated or apportioned to this state in a manner consistent with the method of allocation or apportionment imposed by the other state or country on the business income of the team that has its operations based in this state.",
    "(e) For purposes of the minimum tax imposed under Sections 23151 and 23151.1, an entity which operates a professional athletic team shall be treated as a corporation. The liability under Sections 23151 and 23151.1 of any corporation owning any portion or share of an entity shall be satisfied by payment of the minimum tax by that entity, if the corporation is not otherwise doing business in this state."]
  -- CA:25110@RTC25110.202623645
  | .tax25110 =>
    ["(a) Notwithstanding Section 25101, a qualified taxpayer, as defined in paragraph (2) of subdivision (b), that is subject to the tax imposed under this part, may elect to determine its income derived from or attributable to sources within this state pursuant to a water’s-edge election in accordance with the provisions of this part, as modified by this article. A taxpayer, that makes a water’s-edge election on or after January 1, 2006, shall take into account that portion of its own income and apportionment factors and the income and apportionment factors of its affiliated entities to the extent provided below:",
    "(1) The entire income and apportionment factors of any of the following corporations:",
    "(A) Domestic international sales corporations, as described in Sections 991 to 994, inclusive, of the Internal Revenue Code.",
    "(B) Any corporation (other than a bank), regardless of the place where it is incorporated if the average of its property, payroll, and sales factors within the United States is 20 percent or more.",
    "(C) Corporations that are incorporated in the United States, excluding corporations making an election pursuant to Sections 931 to 934, inclusive, of the Internal Revenue Code.",
    "(D) Export trade corporations, as described in Sections 970 and 971 of the Internal Revenue Code.",
    "(2) (A) With respect to a corporation that is not described in subparagraphs (A), (B), (C), and (D) of paragraph (1), as provided in either one or both of the following clauses:",
    "(i) The income and apportionment factors of that corporation to the extent of its income derived from or attributable to sources within the United States and its factors assignable to a location within the United States in accordance with paragraph (3) of subdivision (b). Income of that corporation derived from or attributable to sources within the United States as determined by federal income tax laws shall be limited to, and determined from, the books of account maintained by the corporation with respect to its activities conducted within the United States.",
    "(ii) The income and apportionment factors of that corporation that is a “controlled foreign corporation,” as defined in Section 957 of the Internal Revenue Code, relating to controlled foreign corporations; United States persons, to the extent determined by multiplying the income and apportionment factors of that corporation without application of this subparagraph by a fraction not to exceed one, the numerator of which is the “Subpart F income” of that corporation for that taxable year and the denominator of which is the “earnings and profits” of that corporation for that taxable year.",
    "(B) For purposes of this paragraph, both of the following apply:",
    "(i) “Subpart F income” means “Subpart F income” as defined in Section 952 of the Internal Revenue Code.",
    "(ii) “Earnings and profits” means “earnings and profits” as described in Section 964 of the Internal Revenue Code, relating to miscellaneous provisions.",
    "(3) The income and apportionment factors of the corporations described in this subdivision shall be taken into account only to the extent that they would have been taken into account had no election under this section been made.",
    "(4) The Franchise Tax Board shall prescribe regulations to coordinate implementation of subparagraph (A) of paragraph (2) to prevent multiple inclusion or exclusion of income and factors in situations where the same item of income is described in both clauses.",
    "(b) For purposes of this article and Section 24411, all of the following definitions apply:",
    "(1) An “affiliated corporation” means a corporation that is a member of a commonly controlled group as defined in Section 25105.",
    "(2) A “qualified taxpayer” means a corporation that does both of the following:",
    "(A) Files with the state tax return, on which the water’s-edge election is made, a consent to the taking of depositions, at the time and place most reasonably convenient to all parties, from key domestic corporate individuals and to the acceptance of subpoenas duces tecum requiring reasonable production of documents to the Franchise Tax Board, as provided in Section 19504, by the Office of Tax Appeals, as provided in Division 4.1 (commencing with Section 30000) of Title 18 of the California Code of Regulations, or by the courts of this state, as provided in Chapter 2 (commencing with Section 1985) of Title 3 of Part 4 of, and Chapter 9 (commencing with Section 2025.010) of Title 4 of Part 4 of, the Code of Civil Procedure. The consent relates to issues of jurisdiction and service and does not waive any defenses that a taxpayer may otherwise have. The consent shall remain in effect as long as the water’s-edge election is in effect, and shall be limited to providing that information necessary to review or adjust income or deductions in a manner authorized by Section 482, 861, Subpart F of Part III of Subchapter N, or similar provisions, of the Internal Revenue Code, together with the regulations adopted pursuant to those provisions, and for the conduct of an investigation with respect to any unitary business in which the taxpayer may be involved.",
    "(B) Agrees that, for purposes of this article, dividends received by any corporation whose income and apportionment factors are taken into account pursuant to subdivision (a) from either of the following are functionally related dividends and shall be presumed to be business income:",
    "(i) A corporation of which more than 50 percent of the voting stock is owned, directly or indirectly, by members of the unitary group and which is engaged in the same general line of business.",
    "(ii) Any corporation that is either a significant source of supply for the unitary business or a significant purchaser of the output of the unitary business, or that sells a significant part of its output or obtains a significant part of its raw materials or input from the unitary business. “Significant,” as used in this subparagraph, means an amount of 15 percent or more of either input or output.",
    "All other dividends shall be classified as business or nonbusiness income without regard to this subparagraph.",
    "(3) The definitions and locations of property, payroll, and sales shall be determined under the laws and regulations that set forth the apportionment formulas used by the individual states to assign net income subject to taxes on, or measured by, net income in that state. If a state does not impose a tax on, or measured by, net income or does not have laws or regulations with respect to the assignment of property, payroll, and sales, the laws and regulations provided in Article 2 (commencing with Section 25120) shall apply.",
    "Sales shall be considered to be made to a state only if the corporation making the sale may otherwise be subject to a tax on, or measured by, net income under the Constitution or laws of the United States, and shall not include sales made to a corporation whose income and apportionment factors are taken into account pursuant to subdivision (a) in determining the amount of income of the taxpayer derived from or attributable to sources within this state.",
    "(4) “The United States” means the 50 states of the United States and the District of Columbia.",
    "(c) All references in this part to income determined pursuant to Section 25101 shall also mean income determined pursuant to this section."]
  -- CA:25111@RTC25111.20036339
  | .tax25111 =>
    ["(a) For taxable years beginning before January 1, 2003, the making of a water’s-edge election as provided for in Section 25110 shall be made by contract with the Franchise Tax Board in the original return for a year and shall be effective only if every taxpayer that is a member of the water’s-edge group and which is subject to tax under this part makes the election. A single taxpayer that is engaged in more than one business activity subject to allocation and apportionment as provided in Article 2 (commencing with Section 25120) of Chapter 17 may make a separate election for each business. The form and manner of making the water’s-edge election shall be prescribed by the Franchise Tax Board. Each contract making a water’s-edge election shall be for an initial term of 84 months, except as provided in subdivision (b). Each contract shall provide that on the anniversary date of the contract or any other annual date specified by the contract a year shall be added automatically to the initial term unless notice of nonrenewal is given as provided in subdivision (d). An affiliated corporation that is a member of the water’s-edge group and subsequently becomes subject to tax under this part or is a nonelecting taxpayer that is subsequently proved to be a member of the water’s-edge group pursuant to a Franchise Tax Board audit determination, as evidenced by a notice of deficiency proposed to be assessed or a notice of tax change, shall be deemed to have elected.",
    "No water’s-edge election shall be made for a taxable year beginning prior to January 1, 1988.",
    "(b) A water’s-edge election may be terminated by a taxpayer prior to the end of the 84-month period if either of the following occurs:",
    "(1) The taxpayer is acquired directly or indirectly by a nonelecting entity which alone or together with those affiliates included in its combined report is larger than the taxpayer as measured by equity capital.",
    "(2) With the permission of the Franchise Tax Board.",
    "(c) In granting a change of election, the Franchise Tax Board shall impose any conditions that are necessary to prevent the avoidance of tax or to clearly reflect income for the period the election was, or was purported to be, in effect. These conditions may include a requirement that income, including dividends paid from income earned while a water’s-edge election was in effect, which would have been included in determining the income of the taxpayer from sources within and without this state pursuant to Section 25101 but for the water’s-edge election shall be included in income in the year in which the election is changed.",
    "(d) If the taxpayer desires in any year not to renew the election, the taxpayer shall serve written notice of nonrenewal upon the board at least 90 days in advance of the annual renewal date. Unless that written notice is provided to the board, the election shall be considered renewed as provided in subdivision (a).",
    "(e) If the taxpayer serves notice of intent in any year not to renew the existing water’s-edge election, that existing election shall remain in effect for the balance of the period remaining since the original election or the last renewal of the election, as the case may be.",
    "(f) To the extent that a taxpayer would have been required to file on a water’s-edge basis in its first taxable year beginning on or after January 1, 2003, pursuant to a water’s-edge election made in a prior year under this section, the terms of this section no longer apply and that election shall be deemed to have been made under the terms of Section 25113. However, the commencement date of the election made in a prior year under this section shall continue to be treated as the commencement date of the water’s-edge election period for purposes of applying the provisions of Section 25113."]
  -- CA:25111.1@RTC25111.1.2000862219
  | .tax25111z1 =>
    ["(a) For any taxable year beginning on or after January 1, 1994, consideration for water’s-edge contracts in existence as of that date is no longer provided for by law. Contracts entered into for taxable years beginning prior to January 1, 1994, are rescinded for any periods remaining on those contracts commencing on the first day of the taxpayer’s first taxable year that begins on or after January 1, 1994. Any fiscal year taxpayer whose contract is in effect as of December 31, 1993, shall continue to be bound by that contract until the close of its taxable year after January 1, 1994, and before December 31, 1994.",
    "(b) Notwithstanding subdivision (a), and except for the purposes of Section 25115, all taxpayers that are members of a water’s-edge group consisting of taxpayers with different taxable years shall continue to be bound by the contract in effect as of December 31, 1993, until the taxable year beginning prior to January 1, 1994, and ending in 1994 for each of the taxpayer members of the water’s-edge group has ended."]
  -- CA:25112@RTC25112.2000862220
  | .tax25112 =>
    ["(a) If a taxpayer electing to file under Section 25110 fails to supply any information described in subdivision (b), the taxpayer shall pay a penalty of one thousand dollars ($1,000) for each taxable year with respect to which the failure occurs.",
    "(b) A taxpayer electing to file pursuant to Section 25110 shall do all of the following:",
    "(1) Retain and make available to the Franchise Tax Board, upon request, the documents and information, including any questionnaires completed and submitted to the Internal Revenue Service or qualified states, that are necessary to audit issues involving attribution of income to the United States or foreign jurisdictions under Sections 482, 861, 863, 902, and 904, and Subpart F of Part III of Subchapter N, or similar sections of the Internal Revenue Code.",
    "(2) Identify, upon request, principal officers or employees who have substantial knowledge of, and access to, documents and records that discuss pricing policies, profit centers, cost centers, and the methods of allocating income and expense among these centers. The information shall include the employees’ titles and addresses.",
    "(3) Retain and make available, upon request, all documents and correspondence ordinarily available to a corporation included in the water’s-edge election that are submitted to, or obtained from, the Internal Revenue Service, foreign countries or their territories or possessions, and competent authority pertaining to ruling requests, rulings, settlement resolutions, and competing claims involving jurisdictional assignment and sourcing of income that affect the assignment of income to the United States. The documents shall include all ruling requests and rulings on reorganizations involving foreign incorporation of branches, all ruling requests and rulings on changing a corporation’s jurisdictional incorporation, and all documents that are ordinarily available to a corporation included in the water’s-edge election that pertain to the determination of foreign tax liability, including examination reports issued by foreign taxing administrations. If the documents have been translated, the translations shall be furnished.",
    "(4) Retain and make available, upon request, information filed with the Internal Revenue Service to comply with Sections 6038, 6038A, 6038B, 6038C, and 6041 of the Internal Revenue Code.",
    "(5) Upon request, prepare and make available for each corporation organized or created under the laws of the United States or a political subdivision thereof, of which 50 percent or more of its voting stock is directly or indirectly owned or controlled, the information that would be included in the forms described in paragraph (4) if those forms were required for United States corporations.",
    "(6) Retain and make available, upon request, all state tax returns filed by each corporation included under subdivision (a) in each state, including the District of Columbia.",
    "(7) Comply with reasonable requests for information necessary to determine or verify its net income, apportionment factors, or the geographic source of that income pursuant to the Internal Revenue Code.",
    "(8) For purposes of this subdivision, information for any year shall be retained for that period of time in which the taxpayer’s income or franchise tax liability to this state may be subject to adjustment, including all periods in which additional income or franchise taxes may be assessed or during which an appeal is pending before the State Board of Equalization or a lawsuit is pending in the courts of this state or the United States with respect to California franchise or income tax.",
    "(c) If the failure continues for more than 90 days after the date on which the Franchise Tax Board mails notice of that failure to the taxpayer, the taxpayer shall pay a penalty (in addition to the amount required under subdivision (a)) of one thousand dollars ($1,000) for each 30-day period (or fraction thereof) during which the failure continues after the expiration of the 90-day period. The increase in any penalty under this subdivision shall not exceed twenty-four thousand dollars ($24,000).",
    "(d) If the taxpayer fails to comply substantially with any formal document request arising out of the examination of the tax treatment of any item (hereafter in this section referred to as the “examined item”) before the 90th day after the date of the mailing of the request, any court having jurisdiction of a civil proceeding in which the tax treatment of the examined item is an issue may, upon motion by the Franchise Tax Board, prohibit the introduction by the taxpayer of documentation covered by that request.",
    "(e) For purposes of this section, the time in which information is to be furnished (and the beginning of the 90-day period after notice by the Franchise Tax Board) shall be treated as beginning not earlier than the last day on which reasonable cause existed for failure to furnish the information.",
    "(f) This section shall not apply with respect to any requested documentation if the taxpayer establishes that the failure to provide the documentation, as requested by the Franchise Tax Board, is due to reasonable cause. For purposes of subdivision (d), the fact that a foreign jurisdiction would impose a civil or criminal penalty on the taxpayer (or any other person) for disclosing the requested documentation is not reasonable cause unless, after in-camera review of the documentation, the court finds otherwise.",
    "(g) For purposes of this section, the term “formal document request” means any request (made after the normal request procedures have failed to produce the requested documentation) for the production of documentation that is mailed by registered or certified mail to the taxpayer at its last known address and that sets forth all of the following:",
    "(1) The time and place for the production of the documentation.",
    "(2) A statement of the reason the documentation previously produced (if any) is not sufficient.",
    "(3) A description of the documentation being sought.",
    "(4) The consequences to the taxpayer of the failure to produce the documentation described in this section.",
    "(h) Notwithstanding any other law or rule of law, any taxpayer to whom a formal document request is mailed may begin a proceeding to quash that request not later than the 90th day after the date the request was mailed. In that proceeding, the Franchise Tax Board may seek to compel compliance with the request.",
    "(i) The superior courts of the State of California for the Counties of Los Angeles, Sacramento, and San Diego, and for the City and County of San Francisco shall have jurisdiction to hear any proceeding brought under subdivision (h). An order denying the petition shall be deemed a final order that may be appealed.",
    "The running of the 90-day period referred to in subdivision (c) shall be suspended during any period during which a proceeding brought under subdivision (h) is pending.",
    "(j) For purposes of this section, “documentation” means any documentation which may be relevant or material to the tax treatment of the examined item.",
    "(k) The Franchise Tax Board, and any court having jurisdiction over a proceeding under subdivision (g), may extend the 90-day period referred to in subdivision (b).",
    "(l) If any corporation takes any action as provided in subdivision (h), the running of any period of limitations under Sections 19057 to 19067, inclusive (relating to the assessment and collection of tax), or under Section 19704 (relating to criminal prosecutions) with respect to that corporation shall be suspended for the period during which the proceedings under subdivision (h) and appeals thereto are pending."]
  -- CA:25113@RTC25113.20202974
  | .tax25113 =>
    ["(a) Except as provided in subdivision (f), for taxable years beginning on or after January 1, 2003, the election provided for in Section 25110 shall be made on an original, timely filed return for the year of the election. The election will be considered valid if both of the following conditions are satisfied:",
    "(1) The tax is computed in a manner consistent with a water’s-edge election.",
    "(2) A written notification of election is filed with the return on a form prescribed by the Franchise Tax Board. Pursuant to regulations promulgated under this section, the Franchise Tax Board may accept the filing of other objective evidence that supports the conclusion that a water’s-edge election was intended in lieu of notification on the designated form.",
    "(b) Except as otherwise provided, a water’s-edge election shall be effective only if made by every member of the self-assessed combined reporting group that is subject to taxation under this part.",
    "(1) An election made on a group return of a self-assessed combined reporting group shall constitute an election by each taxpayer member included in that group return, unless one of those taxpayers files a separate return in which no election is made and paragraph (2) does not apply.",
    "(2) A taxpayer that fails to make an election on its own timely filed original return shall be deemed to have elected if either of the following applies:",
    "(A) It has a parent corporation that is an electing taxpayer that included the income and apportionment factors of the nonelecting taxpayer in the self-assessed combined reporting group reflected in the electing parent’s timely filed original return, including a group return.",
    "(B) The income and apportionment factors of the nonelecting taxpayer are reflected in the self-assessed combined reporting group of a timely filed original return of an electing taxpayer, and the notification of election filed by the electing taxpayer pursuant to paragraph (2) of subdivision (a) is signed by an officer or other authorized agent of either a parent corporation of the nonelecting taxpayer or another corporation with authority to bind the nonelecting taxpayer to an election.",
    "(3) For purposes of this subdivision, a “parent corporation” of the taxpayer is a corporation that owns or constructively owns stock possessing more than 50 percent of the voting power of the taxpayer as determined under subdivisions (e) and (f) of Section 25105.",
    "(4) If a corporation that is a member of a combined reporting group is not itself subject to taxation under this part in the year for which the water’s-edge election is made, but subsequently becomes subject to taxation under this part, that corporation shall be deemed to have elected with the other taxpayer members of the combined reporting group.",
    "(5) If a unitary corporation not incorporated in the United States that is not itself subject to taxation under this part in the year for which the valid water’s-edge election is made, but subsequently becomes subject to taxation under this part solely due to subdivision (b) of Section 23101 in a taxable year beginning on or after January 1, 2021, that corporation shall be deemed to have elected with the other members of the unitary combined reporting group.",
    "(6) A taxpayer that is engaged in more than one apportioning trade or business as defined in paragraph (6) of subdivision (d) of Section 25128 may make a separate election for each apportioning trade or business.",
    "(c) A water’s-edge election shall remain in effect or be terminated in accordance with this subdivision.",
    "(1) Except as otherwise provided in this subdivision, if one or more electing taxpayer members of a combined reporting group later become disaffiliated or otherwise cease to be included in the combined reporting group, the water’s-edge election shall remain in effect as to both the departing taxpayer members and any remaining taxpayer members.",
    "(2) If an electing taxpayer and a nonelecting taxpayer become members of a new unitary affiliate group, the nonelecting taxpayer shall be deemed to have elected if the value of the total business assets of the electing taxpayer, and its component unitary group, if any, is larger than the value of the total business assets of the nonelecting taxpayer, and its component unitary group, if any. Otherwise, the water’s-edge election shall be automatically terminated at the time the electing members become part of the combined report. For purposes of applying paragraphs (9) and (10), the commencement date of the deemed election shall be the same as the commencement date of the electing taxpayers.",
    "(3) If taxpayers filing under water’s-edge elections with different commencement dates become members of a new unitary affiliate group, the earliest election date shall be deemed to apply to all electing taxpayers if the total business assets of the earlier electing taxpayer, and its component unitary group, if any, is larger than the value of the total business assets of the later electing taxpayer, and its component unitary group, if any. Otherwise, the later election commencement date shall apply to all electing taxpayers.",
    "(4) (A) If a taxpayer with an election that has been terminated under paragraph (9) or (10) becomes a member of a new unitary affiliate group that includes another electing or nonelecting taxpayer not affected by those paragraphs, any water’s-edge election of the other taxpayer member, if applicable, shall terminate, and any restrictions on making a new water’s-edge election, relating to an election terminated under those paragraphs, shall apply to all taxpayer members of the new unitary affiliate group if the total business assets of the taxpayer with the terminated election, and its component unitary group, if any, is larger than the other taxpayer, and its component unitary group, if any. Otherwise, paragraph (2) shall apply, if applicable. If paragraph (2) does not apply, all taxpayer members of the new unitary affiliate group will be treated as nonelecting taxpayers that are not subject to any restrictions on making a new water’s-edge election.",
    "(B) If two nonelecting taxpayers with different termination dates under paragraph (9) or (10) become members of a new unitary affiliate group, the earliest termination date shall be deemed to apply to all nonelecting taxpayers, as well as any restrictions on making a new water’s-edge election relating to that termination, if the total business assets of the earlier terminating taxpayer, and its component unitary group, if any, is larger than the value of the total business assets of the later terminating taxpayer, and its component unitary group, if any. Otherwise, the later termination date, and the related restrictions on making a new water’s-edge election, shall apply to all taxpayer members of the new unitary affiliate group.",
    "(5) (A) Except as provided in subparagraph (B), if one or more electing taxpayers did not report their income and apportionment factors as members of a combined reporting group with one or more nonelecting taxpayers, and, pursuant to a Franchise Tax Board audit determination, the nonelecting taxpayers, are properly in the same combined reporting group as the electing taxpayers, the water’s-edge election of the electing taxpayers shall remain in effect and the nonelecting taxpayers shall be deemed to have made a water’s-edge election. The commencement date of the deemed water’s-edge election shall be the same as the commencement date of the electing taxpayers.",
    "(B) Subparagraph (A) may not apply if the value of total business assets of the electing taxpayers does not exceed the value of total business assets of the nonelecting taxpayers. In that event, the water’s-edge election of each electing taxpayer is terminated as of the date the nonelecting taxpayers are, pursuant to the audit determination described in subparagraph (A), properly included in the same combined reporting group as the electing taxpayers.",
    "(C) For purposes of applying the business asset test of this paragraph, the term “business assets” shall have the same meaning as subparagraph (A) of paragraph (6), except that the business assets of other members of the unitary affiliate group that are not taxpayers shall not be taken into account.",
    "(D) Notwithstanding subparagraph (A), nonelecting taxpayers may not be deemed to have made a water’s-edge election if the Franchise Tax Board audit determination described in subparagraph (A) is withdrawn or otherwise overturned.",
    "(6) For purposes of paragraphs (2) to (5), inclusive, the following shall apply:",
    "(A) “Business assets” are assets, including intangible assets, other than stock of a member of the unitary affiliate group, which are used in the conduct of the business of the unitary affiliate group or would produce business income to the unitary affiliate group, if an election were not in place, if the assets were sold. Business assets shall be valued at net book value.",
    "(B) The phrase “unitary affiliate group” refers to all of those corporations that would constitute a unitary group if a water’s-edge election were not made.",
    "(C) The phrase “new unitary affiliate group” refers to a unitary affiliate group that is created by a new affiliation of two or more corporations, or by the addition of one or more new members to an existing unitary affiliate group.",
    "(D) The phrase “component unitary group” means that portion of a group of corporations that have become members of a new unitary affiliate group that were members of their own respective unitary affiliate group prior to entering the new unitary affiliate group, disregarding any corporations that did not become part of the new unitary group.",
    "(7) In the application of paragraphs (2) to (4), inclusive, a series of acquisitions as steps of a single transaction shall be aggregated as a single change of membership.",
    "(8) In the event of a merger or consolidation, the water’s-edge status and election commencement date or termination date of the surviving corporation shall be consistent with the result that would have been obtained under paragraphs (2) to (4), inclusive, if the surviving corporation had acquired the stock of the transferor corporation.",
    "(9) A water’s-edge election may be terminated without the consent of the Franchise Tax Board after it has been in effect for at least 84 months. The termination shall be made on an original, timely filed return for the first year in which the water’s-edge election is to be terminated. To be effective, the termination shall be made by every taxpayer that is a member of the water’s-edge group in the same manner as the election provided under subdivisions (a) and (b).",
    "(10) A water’s-edge election may be terminated before the 84-month period described in paragraph (9) has elapsed, but only with the consent of the Franchise Tax Board. A request for termination shall be made at the time and in the manner specified by the Franchise Tax Board.",
    "(A) The request may be granted for good cause. For purposes of this section, good cause shall have the same meaning as specified in Treasury Regulations Section 1.1502-75(c).",
    "(B) The Franchise Tax Board shall consent to a termination requested by all members of a water’s-edge group, if the purpose of the request is to permit the state to contract with an expatriate corporation, or its subsidiary, pursuant to paragraph (2) of subdivision (b) of Section 10286 of the Public Contract Code. A water’s-edge election terminated pursuant to this subparagraph shall, however, be effective for the year in which the expatriate corporation, or its subsidiary, enters into the contract with the state.",
    "(11) Except for deemed elections as provided in paragraphs (2), (4), and (5), if a water’s-edge election is terminated under paragraph (9) or (10), another election may not be made under this section for any taxable year that begins within the 84-month period following the last day of the election period that was terminated. The Franchise Tax Board may waive the application of this prohibition period for good cause.",
    "(12) A water’s-edge election shall remain in effect until terminated.",
    "(d) For purposes of this section, the following shall apply:",
    "(1) A “combined reporting group” means those corporations whose income and apportionment factors are properly considered pursuant to this chapter in computing the income of the individual taxpayer that is derived from or attributable to sources within this state, taking into account a valid water’s-edge election.",
    "(2) A “group return” refers to the single return which taxpayer members of a combined reporting group may elect by contract to file, in the form and manner prescribed by the Franchise Tax Board, in lieu of filing their own respective returns.",
    "(3) A “self-assessed combined reporting group” means that group of corporations whose income and apportionment factors are reflected in a combined report prepared pursuant to this chapter in a timely filed return, taking into account the effects of a purported water’s-edge election, whether or not the membership of the corporations in that combined report was correctly determined.",
    "(e) The Franchise Tax Board may prescribe any regulations as may be necessary or appropriate to carry out the purposes of this section.",
    "(f) To the extent that a taxpayer would have been required to file on a water’s-edge basis in its first taxable year beginning on or after January 1, 2003, pursuant to a water’s-edge election made in a prior year under Section 25111, the terms of Section 25111 may not apply and the election shall be deemed to have been made under the terms of this section. However, the commencement date of the election made in a prior year under Section 25111 shall continue to be treated as the commencement date of the water’s-edge election period for purposes of applying this section."]
  -- CA:25114@RTC25114.20073061
  | .tax25114 =>
    ["(a) The Franchise Tax Board, for purposes of administering the provisions of this article, shall examine all returns filed by taxpayers subject to these provisions.",
    "(b) (1) In any case of two or more organizations, trades, or businesses, whether or not organized in the United States and whether or not affiliated, owned or controlled directly or indirectly by the same interests, the Franchise Tax Board may distribute, apportion, or allocate gross income, deductions, credits, or allowances between or among these organizations, trades, or businesses, if the board determines that the distribution, apportionment, or allocation is necessary in order to prevent evasion of taxes or clearly to reflect the income of any of these organizations, trades, or businesses. In the case of any transfer, or license, of intangible property, within the meaning of Section 936(h)(3)(B) of the Internal Revenue Code, the income with respect to that transfer or license shall be commensurate with the income attributable to the intangible property.",
    "(2) In making distributions, apportionments, and allocations under this section, the Franchise Tax Board shall generally follow the rules, regulations, and procedures of the Internal Revenue Service in making audits under Section 482 of the Internal Revenue Code. Any of these rules, regulations, and procedures adopted by the Franchise Tax Board shall not be subject to review by the Office of Administrative Law.",
    "(3) If the Internal Revenue Service has conducted a detailed audit pursuant to Section 482 of the Internal Revenue Code or Subchapter N of Chapter 1 of Subtitle A of the Internal Revenue Code and has made adjustments pursuant to those provisions, it shall be presumed, to the extent that the provisions relate to the determination of the amount of income and factors required to be taken into account pursuant to Section 25110, that no further adjustments are necessary for this state’s purposes. If the Internal Revenue Service has conducted a detailed audit pursuant to Section 482 of the Internal Revenue Code or Subchapter N of Chapter 1 of Subtitle A of the Internal Revenue Code and has made or proposed no adjustments to the transactions examined, it shall be presumed, to the extent that the provisions relate to the determination of the amount of income and factors required to be taken into account pursuant to Section 25110, that no adjustment is necessary for this state’s purposes. These presumptions apply to all Internal Revenue Service audit determinations, including determinations made by the Appeals and Competent Authority. These presumptions shall be overcome if the Franchise Tax Board or the taxpayer demonstrates that an adjustment or a failure to make an adjustment was erroneous, if it demonstrates that the results of such an adjustment would produce a minimal tax change for federal purposes because of correlative or offsetting adjustments or for other reasons, or if substantially the same federal tax result was obtained under other sections of the Internal Revenue Code. No inference shall be drawn from an Internal Revenue Service failure to audit international transactions pursuant to Section 482 of the Internal Revenue Code or Subchapter N of Chapter 1 of Subtitle A of the Internal Revenue Code and it shall not be presumed that any of those transactions were correctly reported.",
    "(c) The amendments made to this section by the act adding this subdivision shall apply to examinations commenced by the Franchise Tax Board on or after the effective date of that act. An examination will be considered commenced when a taxpayer is first contacted by the Franchise Tax Board concerning any examination with respect to the taxpayer’s return."]
end TaxLaw.CorporateEarningsReplacementInCaliforniaLaw
