import TaxLaw.InterestWhenRecaptured
namespace TaxLaw.ReplacementLaw
open Lean
-- Compare complete normalized bodies. Only the listed questions have semantics here.
inductive Code where
  | involuntary
  | originally
  | cashRule
  | assessment
  | authority
  | shares
  | irrigation
  | disease
  | weather
  | estate
  | farm
  | paragraphs
  | parcel
  | elsewhere
  | toxic
  | cleanAgain
  | denied
  | positions
  | corporateLoss
  | fxCompany
  | mark
  | acquiredDividend
  | historicalDividend
  | deduction
  | distributed
  | differentTest
  | specialAmount
  | merchandise
  | stateInventory
  | soldContract
  | reductions
  | vessel
  | landRent
  | lending
  | imports
  | stateImports
  | businessSale
  | stateSale
  | divested
  | agriculture
  | adjustments
  | corporation
  | substitution
  | donor
  | giftTax
  | maritime
  | oldDeductions
  deriving DecidableEq,Repr,ToJson,FromJson
def Code.words : Code → List String
  -- US:1033
  | .involuntary =>
    ["If property (as a result of its destruction in whole or in part, theft, seizure, or requisition or condemnation or threat or imminence thereof) is compulsorily or involuntarily converted—",
     "Into property similar or related in service or use to the property so converted, no gain shall be recognized.",
     "Into money or into property not similar or related in service or use to the converted property, the gain (if any) shall be recognized except to the extent hereinafter provided in this paragraph:",
     "If the taxpayer during the period specified in subparagraph (B), for the purpose of replacing the property so converted, purchases other property similar or related in service or use to the property so converted, or purchases stock in the acquisition of control of a corporation owning such other property, at the election of the taxpayer the gain shall be recognized only to the extent that the amount realized upon such conversion (regardless of whether such amount is received in one or more taxable years) exceeds the cost of such other property or such stock. Such election shall be made at such time and in such manner as the Secretary may by regulations prescribe. For purposes of this paragraph—",
     "no property or stock acquired before the disposition of the converted property shall be considered to have been acquired for the purpose of replacing such converted property unless held by the taxpayer on the date of such disposition; and",
     "the taxpayer shall be considered to have purchased property or stock only if, but for the provisions of subsection (b) of this section, the unadjusted basis of such property or stock would be its cost within the meaning of section 1012.",
     "The period referred to in subparagraph (A) shall be the period beginning with the date of the disposition of the converted property, or the earliest date of the threat or imminence of requisition or condemnation of the converted property, whichever is the earlier, and ending—",
     "2 years after the close of the first taxable year in which any part of the gain upon the conversion is realized, or",
     "subject to such terms and conditions as may be specified by the Secretary, at the close of such later date as the Secretary may designate on application by the taxpayer. Such application shall be made at such time and in such manner as the Secretary may by regulations prescribe.",
     "If a taxpayer has made the election provided in subparagraph (A), then—",
     "the statutory period for the assessment of any deficiency, for any taxable year in which any part of the gain on such conversion is realized, attributable to such gain shall not expire prior to the expiration of 3 years from the date the Secretary is notified by the taxpayer (in such manner as the Secretary may by regulations prescribe) of the replacement of the converted property or of an intention not to replace, and",
     "such deficiency may be assessed before the expiration of such 3–year period notwithstanding the provisions of section 6212(c) or the provisions of any other law or rule of law which would otherwise prevent such assessment.",
     "If the election provided in subparagraph (A) is made by the taxpayer and such other property or such stock was purchased before the beginning of the last taxable year in which any part of the gain upon such conversion is realized, any deficiency, to the extent resulting from such election, for any taxable year ending before such last taxable year may be assessed (notwithstanding the provisions of section 6212(c) or 6501 or the provisions of any other law or rule of law which would otherwise prevent such assessment) at any time before the expiration of the period within which a deficiency for such last taxable year may be assessed.",
     "For purposes of this paragraph—",
     "The term “control” means the ownership of stock possessing at least 80 percent of the total combined voting power of all classes of stock entitled to vote and at least 80 percent of the total number of shares of all other classes of stock of the corporation.",
     "The term “disposition of the converted property” means the destruction, theft, seizure, requisition, or condemnation of the converted property, or the sale or exchange of such property under threat or imminence of requisition or condemnation.",
     "If the property was acquired as the result of a compulsory or involuntary conversion described in subsection (a)(1), the basis shall be the same as in the case of the property so converted—",
     "decreased in the amount of any money received by the taxpayer which was not expended in accordance with the provisions of law (applicable to the year in which such conversion was made) determining the taxable status of the gain or loss upon such conversion, and",
     "increased in the amount of gain or decreased in the amount of loss to the taxpayer recognized upon such conversion under the law applicable to the year in which such conversion was made.",
     "In the case of property purchased by the taxpayer in a transaction described in subsection (a)(2) which resulted in the nonrecognition of any part of the gain realized as the result of a compulsory or involuntary conversion, the basis shall be the cost of such property decreased in the amount of the gain not so recognized; and if the property purchased consists of more than 1 piece of property, the basis determined under this sentence shall be allocated to the purchased properties in proportion to their respective costs.",
     "If the basis of stock in a corporation is decreased under paragraph (2), an amount equal to such decrease shall also be applied to reduce the basis of property held by the corporation at the time the taxpayer acquired control (as defined in subsection (a)(2)(E)) of such corporation.",
     "Subparagraph (A) shall not apply to the extent that it would (but for this subparagraph) require a reduction in the aggregate adjusted bases of the property of the corporation below the taxpayer’s adjusted basis of the stock in the corporation (determined immediately after such basis is decreased under paragraph (2)).",
     "The decrease required under subparagraph (A) shall be allocated—",
     "first to property which is similar or related in service or use to the converted property,",
     "second to depreciable property (as defined in section 1017(b)(3)(B)) not described in clause (i), and",
     "then to other property.",
     "No reduction in the basis of any property under this paragraph shall exceed the adjusted basis of such property (determined without regard to such reduction).",
     "If more than 1 property is described in a clause of subparagraph (C), the reduction under this paragraph shall be allocated among such property in proportion to the adjusted bases of such property (as so determined).",
     "For purposes of this subtitle, if property lying within an irrigation project is sold or otherwise disposed of in order to conform to the acreage limitation provisions of Federal reclamation laws, such sale or disposition shall be treated as an involuntary conversion to which this section applies.",
     "For purposes of this subtitle, if livestock are destroyed by or on account of disease, or are sold or exchanged because of disease, such destruction or such sale or exchange shall be treated as an involuntary conversion to which this section applies.",
     "For purposes of this subtitle, the sale or exchange of livestock (other than poultry) held by a taxpayer for draft, breeding, or dairy purposes in excess of the number the taxpayer would sell if he followed his usual business practices shall be treated as an involuntary conversion to which this section applies if such livestock are sold or exchanged by the taxpayer solely on account of drought, flood, or other weather-related conditions.",
     "In the case of drought, flood, or other weather-related conditions described in paragraph (1) which result in the area being designated as eligible for assistance by the Federal Government, subsection (a)(2)(B) shall be applied with respect to any converted property by substituting “4 years” for “2 years”.",
     "The Secretary may extend on a regional basis the period for replacement under this section (after the application of subparagraph (A)) for such additional time as the Secretary determines appropriate if the weather-related conditions which resulted in such application continue for more than 3 years.",
     "For purposes of subsection (a), if, because of drought, flood, or other weather-related conditions, or soil contamination or other environmental contamination, it is not feasible for the taxpayer to reinvest the proceeds from compulsorily or involuntarily converted livestock in property similar or related in use to the livestock so converted, other property (including real property in the case of soil contamination or other environmental contamination) used for farming purposes shall be treated as property similar or related in service or use to the livestock so converted.",
     "For purposes of subsection (a), if real property (not including stock in trade or other property held primarily for sale) held for productive use in trade or business or for investment is (as the result of its seizure, requisition, or condemnation, or threat or imminence thereof) compulsorily or involuntarily converted, property of a like kind to be held either for productive use in trade or business or for investment shall be treated as property similar or related in service or use to the property so converted.",
     "Paragraph (1) shall not apply to the purchase of stock in the acquisition of control of a corporation described in subsection (a)(2)(A).",
     "A taxpayer may elect, at such time and in such manner as the Secretary may prescribe, to treat property which constitutes an outdoor advertising display as real property for purposes of this chapter. The election provided by this subparagraph may not be made with respect to any property with respect to which an election under section 179(a) (relating to election to expense certain depreciable business assets) is in effect.",
     "An election made under subparagraph (A) may not be revoked without the consent of the Secretary.",
     "For purposes of this paragraph, the term “outdoor advertising display” means a rigidly assembled sign, display, or device permanently affixed to the ground or permanently attached to a building or other inherently permanent structure constituting, or used for the display of, a commercial or other advertisement to the public.",
     "For purposes of this subsection, an interest in real property purchased as replacement property for a compulsorily or involuntarily converted outdoor advertising display defined in subparagraph (C) (and treated by the taxpayer as real property) shall be considered property of a like kind as the property converted without regard to whether the taxpayer’s interest in the replacement property is the same kind of interest the taxpayer held in the converted property.",
     "In the case of a compulsory or involuntary conversion described in paragraph (1), subsection (a)(2)(B)(i) shall be applied by substituting “3 years” for “2 years”.",
     "If the taxpayer’s principal residence or any of its contents is located in a disaster area and is compulsorily or involuntarily converted as a result of a federally declared disaster—",
     "No gain shall be recognized by reason of the receipt of any insurance proceeds for personal property which was part of such contents and which was not scheduled property for purposes of such insurance.",
     "In the case of any insurance proceeds (not described in clause (i)) for such residence or contents—",
     "such proceeds shall be treated as received for the conversion of a single item of property, and",
     "any property which is similar or related in service or use to the residence so converted (or contents thereof) shall be treated for purposes of subsection (a)(2) as property similar or related in service or use to such single item of property.",
     "Subsection (a)(2)(B) shall be applied with respect to any property so converted by substituting “4 years” for “2 years”.",
     "If a taxpayer’s property held for productive use in a trade or business or for investment is located in a disaster area and is compulsorily or involuntarily converted as a result of a federally declared disaster, tangible property of a type held for productive use in a trade or business shall be treated for purposes of subsection (a) as property similar or related in service or use to the property so converted.",
     "The terms “federally declared disaster” and “disaster area” shall have the respective meaning given such terms by section 165(i)(5).",
     "For purposes of this subsection, the term “principal residence” has the same meaning as when used in section 121, except that such term shall include a residence not treated as a principal residence solely because the taxpayer does not own the residence.",
     "If the property which is involuntarily converted is held by a taxpayer to which this subsection applies, subsection (a) shall not apply if the replacement property or stock is acquired from a related person. The preceding sentence shall not apply to the extent that the related person acquired the replacement property or stock from an unrelated person during the period applicable under subsection (a)(2)(B).",
     "This subsection shall apply to—",
     "a C corporation,",
     "a partnership in which 1 or more C corporations own, directly or indirectly (determined in accordance with section 707(b)(3)), more than 50 percent of the capital interest, or profits interest, in such partnership at the time of the involuntary conversion, and",
     "any other taxpayer if, with respect to property which is involuntarily converted during the taxable year, the aggregate of the amount of realized gain on such property on which there is realized gain exceeds $100,000.",
     "In the case of a partnership, subparagraph (C) shall apply with respect to the partnership and with respect to each partner. A similar rule shall apply in the case of an S corporation and its shareholders.",
     "For purposes of this subsection, a person is related to another person if the person bears a relationship to the other person described in section 267(b) or 707(b)(1).",
     "For purposes of this subtitle, if property is sold or otherwise transferred to the Federal Government, a State or local government, or an Indian tribal government to implement hazard mitigation under the Robert T. Stafford Disaster Relief and Emergency Assistance Act (as in effect on the date of the enactment of this subsection) or the National Flood Insurance Act (as in effect on such date), such sale or transfer shall be treated as an involuntary conversion to which this section applies.",
     "For determination of the period for which the taxpayer has held property involuntarily converted, see section 1223.",
     "For treatment of gains from involuntary conversions as capital gains in certain cases, see section 1231(a).",
     "For exclusion from gross income of gain from involuntary conversion of principal residence, see section 121."]
  -- CA:24943@RTC24943.2000862202
  | .originally =>
    ["If property (as a result of its destruction in whole or in part, theft, seizure, or requisition or condemnation or threat or imminence thereof) is compulsorily or involuntarily converted—",
     "(a) Into property similar or related in service or use to the property so converted, no gain shall be recognized.",
     "(b) Into money, and the disposition of the converted property occurred before January 1, 1953, no gain shall be recognized if such money is forthwith in good faith, under regulations prescribed by the Franchise Tax Board, expended in the acquisition of other property similar or related in service or use to the property so converted, or in the acquisition of control of a corporation owning such other property, or in the establishment of a replacement fund. If any part of the money is not so expended, the gain shall be recognized to the extent of the money which is not so expended (regardless of whether such money is received in one or more taxable years and regardless of whether or not the money which is not so expended constitutes gain). For purposes of this subsection and Section 24944, the term “disposition of the converted property” means the destruction, theft, seizure, requisition, or condemnation of the converted property, or the sale or exchange of such property under threat or imminence of requisition or condemnation.",
     "For purposes of this section and Section 24944, the term “control” means the ownership of stock possessing at least 80 percent of the total combined voting power of all classes of stock entitled to vote and at least 80 percent of the total number of shares of all other classes of stock of the corporation."]
  -- CA:24944@RTC24944.2000862203
  | .cashRule =>
    ["If property (as a result of its destruction in whole or in part, theft, seizure, or requisition or condemnation or threat or imminence thereof) is compulsorily or involuntarily converted into money or into property not similar or related in service or use to the converted property, and the disposition of the converted property (as defined in subdivision (b) of Section 24943) occurred after December 31, 1952, the gain (if any) shall be recognized except to the extent hereinafter provided in this section:",
     "(a) If the taxpayer during the period specified in subdivision (b), for the purpose of replacing the property so converted, purchases other property similar or related in service or use to the property so converted, or purchases stock in the acquisition of control of a corporation owning such other property, at the election of the taxpayer the gain shall be recognized only to the extent that the amount realized upon such conversion (regardless of whether such amount is received in one or more taxable years) exceeds the cost of such other property or such stock. Such election shall be made at such time and in such manner as the Franchise Tax Board may by regulations prescribe. For purposes of this subdivision—",
     "(1) No property or stock acquired before the disposition of the converted property shall be considered to have been acquired for the purpose of replacing such converted property unless held by the taxpayer on the date of such disposition; and",
     "(2) The taxpayer shall be considered to have purchased property or stock only if, but for the provisions of Section 24947, the unadjusted basis of such property or stock would be its cost within the meaning of Section 24912.",
     "(b) The period referred to in subdivision (a) shall be the period beginning with the date of the disposition of the converted property, or the earliest date of the threat or imminence of requisition or condemnation of the converted property, whichever is the earlier, and ending—",
     "(1) Two years after the close of the first taxable year in which any part of the gain upon the conversion is realized; or",
     "(2) Subject to such terms and conditions as may be specified by the Franchise Tax Board, at the close of such later date as the Franchise Tax Board may designate on application by the taxpayer. Such application shall be made at such time and in such manner as the Franchise Tax Board may by regulations prescribe.",
     "(c) For purposes of this section and Section 24943, replacement property “similar or related in service or use” shall include, in the case of a nonprofit water utility corporation, personal property used for the transmission or storage of water."]
  -- CA:24945@RTC24945.2000862204
  | .assessment =>
    ["If a taxpayer has made the election provided in Section 24944(a), then—",
     "(a) The statutory period for the assessment of any deficiency, for any taxable year in which any part of the gain on such conversion is realized, attributable to such gain shall not expire prior to the expiration of four years from the date the Franchise Tax Board is notified by the taxpayer (in such manner as the Franchise Tax Board may by regulations prescribe) of the replacement of the converted property or of an intention not to replace; and",
     "(b) Such deficiency may be assessed before the expiration of such four-year period notwithstanding the provisions of any other law or rule of law which would otherwise prevent such assessment."]
  -- CA:24946@RTC24946.2000862205
  | .authority =>
    ["If the election provided in Section 24944(a) is made by the taxpayer and such other property or such stock was purchased before the beginning of the last taxable year in which any part of the gain upon such conversion is realized, any deficiency, to the extent resulting from such election, for any taxable year ending before such last taxable year may be assessed (notwithstanding the provisions of Section 19057 or the provisions of any other law or rule of law which would otherwise prevent such assessment) at any time before the expiration of the period within which a deficiency for such last taxable year may be assessed."]
  -- CA:24947@RTC24947.199761198
  | .shares =>
    ["(a) Section 1033(b) of the Internal Revenue Code, relating to basis of property acquired through involuntary conversion, shall apply, except as otherwise provided.",
     "(b) Section 1033(b)(1) of the Internal Revenue Code is modified by substituting “subdivision (a) of Section 24943” in lieu of “subsection (a)(1).”",
     "(c) Section 1033(b)(2) of the Internal Revenue Code is modified by substituting “subdivision (b) of Section 24943” in lieu of “subsection (a)(2).”",
     "(d) Section 1033(b)(3) of the Internal Revenue Code is modified by substituting “subdivision (b) of Section 24943” in lieu of “subsection (a)(2)(E).”"]
  -- CA:24948@RTC24948.1961846
  | .irrigation =>
    ["For purposes of this part, if property lying within an irrigation project is sold or otherwise disposed of in order to conform to the acreage limitation provisions of federal reclamation laws, such sale or disposition shall be treated as an involuntary conversion to which Sections 24943 to 24949, inclusive, apply."]
  -- CA:24949@RTC24949.1961846
  | .disease =>
    ["For purposes of this part, if livestock are destroyed by or on account of disease, or are sold or exchanged because of disease, such destruction or such sale or exchange shall be treated as an involuntary conversion to which Sections 24943 to 24949, inclusive, apply."]
  -- CA:24949.1@RTC24949.1.200569174
  | .weather =>
    ["(a) For purposes of this part, the sale or exchange of livestock (other than poultry) held by a taxpayer for draft, breeding, or dairy purposes in excess of the number the taxpayer would sell if he or she followed his or her usual business practices shall be treated as an involuntary conversion to which Sections 24943 to 24949, inclusive, apply if the livestock are sold or exchanged by the taxpayer solely on account of drought, flood, or other weather-related conditions.",
     "(b) (1) In the case of drought, flood, or other weather-related conditions described in subdivision (a) that result in the area being designated as eligible for assistance by the federal government, subdivision (b) of Section 24944 shall be applied with respect to any converted property by substituting “four years” for “two years.”",
     "(2) The Franchise Tax Board may extend the period for replacement under Sections 24943 to 24949, inclusive (after the application of paragraph (1)), for the additional time as the Franchise Tax Board determines appropriate if the weather-related conditions that resulted in the application of paragraph (1) continue for more than three years."]
  -- CA:24949.2@RTC24949.2.19844516
  | .estate =>
    ["(a) For purposes of Sections 24943 through 24945, if real property (not including stock in trade or other property held primarily for sale) held for productive use in trade or business or for investment is (as a result of its seizure, requisition, or condemnation, or threat or imminence thereof) compulsorily or involuntarily converted, property of a like kind to be held either for productive use in trade or business or for investment shall be treated as property similar or related in service or use to the property so converted.",
     "(b) (1) Subdivision (a) shall not apply to the purchase of stock in the acquisition of control of a corporation described in subdivision (a) of Section 24944.",
     "(2) Subdivision (a) shall apply with respect to the compulsory or involuntary conversion of any real property only if the disposition of the converted property (within the meaning of subdivision (b) of Section 24943) occurs after December 31, 1960.",
     "(c) (1) A taxpayer may elect, at such time and in such manner as the Franchise Tax Board may prescribe, to treat property which constitutes an outdoor advertising display as real property for purposes of this part with respect to which an election under Section 24356.2 (relating to election to expense certain depreciable business assets) is in effect.",
     "(2) An election made under paragraph (1) may not be revoked without the consent of the Franchise Tax Board.",
     "(3) For purposes of this subdivision, the term “outdoor advertising display” means a rigidly assembled sign, display, or device permanently affixed to the ground or permanently attached to a building or other inherently permanent structure constituting, or used for the display of, a commercial or other advertisement to the public.",
     "(4) For purposes of this subdivision, an interest in real property purchased as replacement property for a compulsorily or involuntarily converted outdoor advertising display defined in paragraph (3) (and treated by the taxpayer as real property) shall be considered property of a like kind as the property converted without regard to whether the taxpayer’s interest in the replacement property is the same kind of interest the taxpayer held in the converted property.",
     "(d) In the case of a compulsory or involuntary conversion described in subdivision (a), paragraph (1) of subdivision (b) of Section 24944 shall be applied by substituting “three years” for “two years.”",
     "(e) Subdivision (d) shall apply with respect to any disposition of converted property (within the meaning of Section 24944) after December 31, 1976."]
  -- CA:24949.3@RTC24949.3.200569175
  | .farm =>
    ["For purposes of Sections 24943 through 24946, if, because of drought, flood, other weather-related conditions, or soil contamination or other environmental contamination, it is not feasible for the taxpayer to reinvest the proceeds from compulsorily or involuntarily converted livestock in property similar or related in use to the livestock so converted, other property (including real property in the case of soil contamination or other environmental contamination) used for farming purposes shall be treated as property similar or related in service or use to the livestock so converted."]
  -- CA:24949.5@RTC24949.5.20101478
  | .paragraphs =>
    ["(a) For purposes of Sections 24943 through 24946, Section 1033(h) of the Internal Revenue Code, relating to special rules for property damaged by federally declared disasters, shall apply, except as otherwise provided.",
     "(b) For purposes of Sections 24943 through 24946, Section 1033(i) of the Internal Revenue Code, relating to replacement property must be acquired from unrelated person in certain cases, shall apply, except as otherwise provided.",
     "(c) For purposes of Sections 24943 through 24946, Section 1033(j) of the Internal Revenue Code, relating to sales or exchanges to implement microwave relocation policy, shall apply, except as otherwise provided.",
     "(d) For purposes of Sections 24943 to 24946, inclusive, Section 1033(k) of the Internal Revenue Code, relating to sales or exchanges under certain hazard mitigation programs, shall apply, except as otherwise provided."]
  -- CA:69@RTC69.20234432
  | .parcel =>
    ["(a) Notwithstanding any other law, pursuant to Section 2 of Article XIIIA of the Constitution, the base year value of property that is substantially damaged or destroyed by a disaster, as declared by the Governor, may be transferred to comparable property within the same county, which is acquired or newly constructed within five years after the disaster, including in the case of the Northridge earthquake, as a replacement for the substantially damaged or destroyed property. At the time the base year value of the substantially damaged or destroyed property is transferred to the replacement property, the substantially damaged or destroyed property shall be reassessed at its full cash value. However, the substantially damaged or destroyed property shall retain its base year value notwithstanding the transfer authorized by this section. If the owner or owners of substantially damaged or destroyed property receive property tax relief under this section, that property shall not be eligible for property tax relief under subdivision (c) of Section 70 in the event of its reconstruction.",
     "(b) The replacement base year value of the replacement property acquired shall be determined in accordance with this section.",
     "The assessor shall use the following procedure in determining the appropriate replacement base year value of comparable replacement property:",
     "(1) If the full cash value of the comparable replacement property does not exceed 120 percent of the full cash value of the property substantially damaged or destroyed, then the adjusted base year value of the property substantially damaged or destroyed shall be transferred to the comparable replacement property as its replacement base year value.",
     "(2) If the full cash value of the replacement property exceeds 120 percent of the full cash value of the property substantially damaged or destroyed, then the amount of the full cash value over 120 percent of the full cash value of the property substantially damaged or destroyed shall be added to the adjusted base year value of the property substantially damaged or destroyed. The sum of these amounts shall become the replacement property’s replacement base year value.",
     "(3) If the full cash value of the comparable replacement property is less than the adjusted base year value of the property substantially damaged or destroyed, then that lower value shall become the replacement property’s base year value.",
     "(4) The full cash value of the property substantially damaged or destroyed shall be the amount of its full cash value immediately prior to its substantial damage or destruction, as determined by the county assessor of the county in which the property is located.",
     "(c) For purposes of this section:",
     "(1) Property is substantially damaged or destroyed if either the land or the improvements sustain physical damage amounting to more than 50 percent of either the land’s or the improvement’s full cash value immediately prior to the disaster. Damage includes a diminution in the value of property as a result of restricted access to the property where the restricted access was caused by the disaster and is permanent in nature.",
     "(2) Replacement property is comparable to the property substantially damaged or destroyed if it is similar in size, utility, and function to the property which it replaces.",
     "(A) Property is similar in function if the replacement property is subject to similar governmental restrictions, such as zoning.",
     "(B) Both the size and utility of property are interrelated and associated with value. Property is similar in size and utility only to the extent that the replacement property is, or is intended to be, used in the same manner as the property substantially damaged or destroyed and its full cash value does not exceed 120 percent of the full cash value of the property substantially damaged or destroyed.",
     "(i) A replacement property or any portion thereof used or intended to be used for a purpose substantially different than the use made of the property substantially damaged or destroyed shall to the extent of the dissimilar use be considered not similar in utility.",
     "(ii) A replacement property or portion thereof that satisfies the use requirement but has a full cash value that exceeds 120 percent of the full cash value of the property substantially damaged or destroyed shall be considered, to the extent of the excess, not similar in utility and size.",
     "(C) To the extent that replacement property, or any portion thereof, is not similar in function, size, and utility, the property, or portion thereof, shall be considered to have undergone a change in ownership when the replacement property is acquired or newly constructed.",
     "(3) “Disaster” means a major misfortune or calamity in an area subsequently proclaimed by the Governor to be in a state of disaster as a result of the misfortune or calamity.",
     "(d) (1) This section applies to any comparable replacement property acquired or newly constructed on or after July 1, 1985.",
     "(2) The amendments made by Chapter 1053 of the Statutes of 1993 apply to any comparable replacement property that is acquired or newly constructed as a replacement for property substantially damaged or destroyed by a disaster occurring on or after October 20, 1991, and to the determination of base year values for the 1991–92 fiscal year and fiscal years thereafter.",
     "(3) The amendments made by Chapter 317 of the Statutes of 2006 apply to any comparable replacement property that is acquired or newly constructed as a replacement for property substantially damaged or destroyed by a disaster occurring on or after July 1, 2003, and to the determination of base year values for the 2003–04 fiscal year and fiscal years thereafter.",
     "(e) Only the owner or owners of the property substantially damaged or destroyed, whether one or more individuals, partnerships, corporations, other legal entities, or a combination thereof, shall receive property tax relief under this section. Relief under this section shall be granted to an owner or owners of substantially damaged or destroyed property obtaining title to replacement property. The acquisition of an ownership interest in a legal entity, which directly or indirectly owns real property, is not an acquisition of comparable property.",
     "(f) Notwithstanding any other law, the board of supervisors of the County of San Diego may by ordinance extend the time period specified in subdivision (a) to transfer the base year value of property that is substantially damaged or destroyed by the Cedar Fire that commenced in October 2003, as declared by the Governor, to comparable property within the same county that is acquired or newly constructed as a replacement for the substantially damaged or destroyed property by two years. This subdivision shall apply to the determination of base year values for the 2003–04 fiscal year and fiscal years thereafter.",
     "(g) The amendments made to this section by the act adding this subdivision shall apply commencing with the lien date for the 2012–13 fiscal year.",
     "(h) (1) Notwithstanding any other law, the time period specified in subdivision (a) to transfer the base year value of qualified property to comparable property, that is within the same county and that is acquired or newly constructed as a replacement for the qualified property, is extended by two years if the last day to transfer the base year value of the qualified property was on or after March 4, 2020, but on or before the COVID-19 emergency termination date or March 4, 2022, whichever is sooner.",
     "(2) Notwithstanding any other law, the time period specified in subdivision (a) to transfer the base year value of qualified property to comparable property, that is within the same county and that is acquired or newly constructed as a replacement for the qualified property, is extended by two years if the qualified property was substantially damaged or destroyed on or after March 4, 2020, but on or before the COVID-19 emergency termination date or March 4, 2022, whichever is sooner.",
     "(3) This subdivision shall apply to the determination of base year values for the 2015–16 fiscal year and fiscal years thereafter.",
     "(4) For purposes of this subdivision, both of the following definitions apply:",
     "(A) “COVID-19 emergency termination date” shall be the date the Governor proclaims the termination of the emergency related to the COVID-19 pandemic that was proclaimed on March 4, 2020, pursuant to the California Emergency Services Act (Chapter 7 (commencing with Section 8550) of Division 1 of Title 2 of the Government Code).",
     "(B) “Qualified property” means property that is substantially damaged or destroyed, as described in paragraph (1) of subdivision (c), by a disaster that is proclaimed by the Governor.",
     "(i) (1) Notwithstanding any law, the time period specified in subdivision (a) to transfer the base year value of qualified property that is substantially damaged or destroyed by a disaster, as declared by the Governor, to comparable property, that is within the same county and that is acquired or newly constructed as a replacement for the property, is extended by three years if the qualified property was substantially damaged or destroyed on or after November 1, 2018, but on or before November 20, 2018.",
     "(2) This subdivision shall apply to the determination of base year values for the 2018–19 fiscal year and fiscal years thereafter.",
     "(3) For purposes of this subdivision, “qualified property” means property that was substantially damaged or destroyed, as described in paragraph (1) of subdivision (c), by the 2018 Camp Fire disaster, as proclaimed by the Governor."]
  -- CA:69.3@RTC69.3.20113513
  | .elsewhere =>
    ["(a) (1) Notwithstanding any other law, pursuant to the authority of paragraph (3) of subdivision (e) of Section 2 of Article XIIIA of the California Constitution, a county board of supervisors, after consultation with affected local agencies located within the boundaries of the county, may adopt an ordinance that authorizes the transfer, subject to the conditions and limitations of this section, of the base year value of real property that is located within another county in this state and has been substantially damaged or destroyed by a disaster to comparable replacement property, including land, of equal or lesser value that is located within the adopting county and has been acquired or newly constructed as a replacement for the damaged or destroyed property within three years after the damage or destruction of the original property.",
     "(2) The base year value of the original property shall be the base year value of the original property as determined in accordance with Section 110.1, with the inflation factor adjustments permitted by subdivision (f) of Section 110.1, determined as of the date immediately prior to the date that the original property was substantially damaged or destroyed. The base year value of the original property shall also include any inflation factor adjustments permitted by subdivision (f) of Section 110.1 for the period subsequent to the date of the substantial damage to, or destruction of, the original property and up to the date the replacement property is acquired or newly constructed, regardless of whether the claimant continued to own the original property during this entire period. The base year or years used to compute the base year value of the original property shall be deemed to be the base year or years of any property to which that base year value is transferred pursuant to this section.",
     "(b) For purposes of this section:",
     "(1) “Affected local agency” means any city, special district, school district, or community college district that receives an annual allocation of ad valorem property tax revenues.",
     "(2) “Claimant” means an owner or owners of real property claiming the property tax relief provided by this section.",
     "(3) “Comparable replacement property” means a replacement property that has a full cash value of equal or lesser value as defined in paragraph (6).",
     "(4) “Consultation” means a noticed hearing that is conducted by a county board of supervisors concerning the adoption of an ordinance described in subdivision (a) and with respect to which all affected local agencies within the boundaries of the county are provided with reasonable notice of the time and the place of the hearing and a reasonable opportunity to appear and participate.",
     "(5) “Disaster” means a major misfortune or calamity in an area subsequently proclaimed by the Governor to be in a state of disaster as a result of the misfortune or calamity.",
     "(6) “Equal or lesser value” means that the amount of the full cash value of the replacement property does not exceed one of the following:",
     "(A) One hundred five percent of the amount of the full cash value of the original property if the replacement property is purchased or newly constructed within the first year following the date of the damage or destruction of the original property.",
     "(B) One hundred ten percent of the amount of the full cash value of the original property if the replacement property is purchased or newly constructed within the second year following the date of the damage or destruction of the original property.",
     "(C) One hundred fifteen percent of the amount of the full cash value of the original property if the replacement property is purchased or newly constructed within the third year following the date of the damage or destruction of the original property.",
     "For purposes of this paragraph, if the replacement property is, in part, purchased and, in part, newly constructed, the date the “replacement property is purchased or newly constructed” is the date of the purchase or the date of completion of new construction, whichever is later.",
     "(7) “Full cash value of the original property” means its full cash value, as determined in accordance with Section 110, immediately prior to its substantial damage or destruction, as determined by the county assessor of the county in which the property is located.",
     "(8) “Full cash value of the replacement property” means its full cash value, as determined in accordance with Section 110.1 as of the date upon which it was purchased or new construction was completed, that is applicable on and after that date.",
     "(9) “Original property” means a building, structure, or other shelter constituting a place of abode, whether real property or personal property, that is owned and occupied by a claimant as his or her principal place of residence, and any land owned by the claimant on which the building, structure, or other shelter is situated, that has been substantially damaged or destroyed by a disaster. For purposes of this paragraph, land constituting a part of original property includes only that area of reasonable size that is used as a site for a residence, and “land owned by the claimant” includes land for which the claimant either holds a leasehold interest described in subdivision (c) of Section 61 or a land purchase contract. For purposes of this paragraph, each unit of a multiunit dwelling shall be considered a separate original property.",
     "(10) “Owner or owners” means an individual or individuals, but does not include any firm, partnership, association, corporation, company, or other legal entity or organization of any kind.",
     "(11) “Replacement property” means a building, structure, or other shelter constituting a place of abode, whether real property or personal property, that is owned and occupied by a claimant as his or her principal place of residence, and any land owned by the claimant on which the building, structure, or other shelter is situated. For purposes of this paragraph, land constituting a part of the replacement property includes only that area of reasonable size that is used as the site for a residence, and “land owned by the claimant” includes land for which the claimant either holds a leasehold interest described in subdivision (c) of Section 61 or a land purchase contract. For purposes of this paragraph, each unit of a multiunit dwelling shall be considered a separate replacement property. “Replacement property” does not include any property, including land or improvements, if the claimant owned any portion of that property prior to the date of the disaster that damaged or destroyed the original property.",
     "(12) “Substantially damaged or destroyed” means property where either the land or the improvements sustain physical damage amounting to more than 50 percent of either the land’s or the improvement’s full cash value immediately prior to the disaster. Damage includes a diminution in the value of property as a result of restricted access to the property where the restricted access was caused by the disaster and is permanent in nature.",
     "(c) At the time the base year value of the substantially damaged or destroyed property is transferred to the replacement property pursuant to an ordinance adopted under this section, the substantially damaged or destroyed property shall be reassessed at its full cash value. However, the substantially damaged or destroyed property shall retain its base year value notwithstanding that transfer. If the owner or owners of substantially damaged or destroyed property receive property tax relief under this section, that property shall not be eligible for property tax relief under subdivision (c) of Section 70 in the event of its reconstruction.",
     "(d) Only the owner or owners of the property that has been substantially damaged or destroyed may receive property tax relief under an ordinance adopted pursuant to this section. Relief under an ordinance adopted pursuant to this section shall be granted to an owner or owners of a substantially damaged or destroyed property obtaining comparable replacement property. The acquisition of an ownership interest in a legal entity that, directly or indirectly, owns real property is not an acquisition of comparable replacement property for purposes of this section.",
     "(e) A timely claim for relief under an ordinance adopted pursuant to this section, in that form as shall be prescribed by the board, shall be filed by the owner with the assessor of the county in which the replacement property is located. No relief under an ordinance adopted pursuant to this section shall be granted unless the claim is filed no later than January 1, 1996, or within three years after the replacement property is acquired or newly constructed, whichever is later.",
     "(f) Any taxes that were levied on the replacement property prior to the filing of a claim on the basis of the replacement property’s new base year value, and any allowable annual adjustments thereto, shall be canceled or refunded to the claimant to the extent that taxes exceed the amount that would be due when determined on the basis of the adjusted new base year value.",
     "(g) This section shall apply to any comparable replacement property of equal or lesser value that is acquired or newly constructed as a replacement for property that has been substantially damaged or destroyed by a disaster occurring on or after October 20, 1991, and to the determination of base year values for the 1991–92 fiscal year and each fiscal year thereafter.",
     "(h) The amendments made to this section by the act adding this subdivision shall apply commencing with the lien date for the 2012–13 fiscal year."]
  -- CA:69.4@RTC69.4.20233123
  | .toxic =>
    ["(a) (1) Notwithstanding any other provision of law, pursuant to the authority of subdivision (i) of Section 2 of Article XIIIA of the California Constitution, the base year value of qualified contaminated property may be transferred, subject to the conditions and limitations of that subdivision and this section, to a comparable replacement property of equal or lesser value that is located in the same county and is acquired or newly constructed as a replacement for the contaminated property, pursuant to subparagraph (A) of paragraph (1) of that subdivision.",
     "(2) The limitation in paragraph (1) requiring that the qualified contaminated property and the replacement property be located in the same county does not apply in a county in which the county board of supervisors adopts a resolution making the provisions of this section applicable to replacement properties acquired to replace qualified contaminated properties located in another county within this state. The resolution shall specify the date on and after which its provisions are applicable. The specified date may be a date earlier than the date on which the county adopts the ordinance, but no earlier than November 3, 1998.",
     "(b) The replacement property shall be acquired or newly constructed within five years after the original property is sold or otherwise transferred.",
     "(c) (1) Upon the sale or transfer of the original property, the assessor shall determine a new base year value for that property in accordance with subdivision (a) of Section 2 of Article XIIIA of the California Constitution and Section 110.1.",
     "(2) This section does not apply unless the sale or transfer of the original property is a change in ownership that does either of the following:",
     "(A) Subjects the original property to reappraisal at its current fair market value in accordance with Section 110.1 or 5803.",
     "(B) Results in a base year value determined in accordance with this section, Section 69, Section 69.3, Section 69.5, or Section 69.6 because the property qualifies under this section, Section 69, Section 69.3, Section 69.5, or Section 69.6 as a replacement dwelling or property.",
     "(d) Property tax relief under this section is not available for a replacement property if the owner or owners of the original property do either of the following:",
     "(1) Receive property tax relief under Section 74.7.",
     "(2) Sign a claim under Section 63.1 or 63.2 allowing the base year value to stay with the original property.",
     "(e) For purposes of this section:",
     "(1) The “original property” means the qualified contaminated property.",
     "(2) “Equal or lesser value” means the amount of the full cash value of a replacement property that does not exceed one of the following:",
     "(A) One hundred five percent of the amount of the full cash value of the original property, if the replacement property is purchased or newly constructed within the first year following the date of the sale of the original property.",
     "(B) One hundred ten percent of the amount of the full cash value of the original property, if the replacement property is purchased or newly constructed within the second year following the date of the sale of the original property.",
     "(C) One hundred fifteen percent of the amount of the full cash value of the original property, if the replacement property is purchased or newly constructed within the third year following the date of the sale of the original property.",
     "(D) One hundred twenty percent of the amount of the full cash value of the original property, if the replacement property is purchased or newly constructed within the fourth year following the date of the sale of the original property.",
     "(E) One hundred twenty-five percent of the amount of the full cash value of the original property, if the replacement property is purchased or newly constructed within the fifth year following the date of the sale of the original property.",
     "For purposes of this paragraph, if the replacement property is, in part, purchased and, in part, newly constructed, the date the replacement property is “acquired or newly constructed” is the date of acquisition or the date of completion of construction, whichever is later.",
     "(3) The base year value of the original property shall be the base year value of the original property as determined in accordance with Section 110.1, with the inflation factor adjustments permitted by subdivision (f) of Section 110.1. The base year value of the original property shall also include any inflation factor adjustments permitted by subdivision (f) of Section 110.1 up to the date the replacement property is acquired or newly constructed, regardless of whether the claimant continued to own the original property during this entire period. The base year or years used to compute the base year value of the original property shall be deemed to be the base year or years of any property to which that base year value is transferred pursuant to this section.",
     "(4) “Fair market value of the replacement property” means the full cash value of the replacement property determined in accordance with Section 110.1 as of the date on which that property was acquired or new construction was completed. If the replacement property is, in part, acquired and, in part, newly constructed, “fair market value of the replacement property” means the fair market value of the land and the improvements as of the date of completion.",
     "(5) “Fair market value of the qualified contaminated property” means the full cash value of the qualified contaminated property, as if that property was not contaminated, determined in accordance with Section 110.1, as of the date of its sale or transfer by the claimant.",
     "(6) “Claimant” means any owner of qualified contaminated property claiming the property tax relief provided by this section.",
     "(7) “Comparable replacement property” means a property that is similar in utility and function to the property that it replaces. Property is similar in function and utility if it is, or is intended to be, used in the same manner as the qualified contaminated property.",
     "(f) (1) A claimant is not eligible for the property tax relief provided by this section unless a claim is filed within three years of the date the replacement property was purchased or the new construction of the replacement property was completed.",
     "(2) The claimant shall provide to the assessor the following information:",
     "(A) Proof that the claimant did not participate or acquiesce in any act or omission that rendered the real property uninhabitable or unusable, as applicable, or is related to any individual or entity that committed that act or omission.",
     "(B) Proof that the qualified contaminated property has been designated as a toxic or environmental hazard or as an environmental cleanup site by an agency of the State of California or the federal government.",
     "(3) The State Board of Equalization shall design the form for claiming eligibility.",
     "(g) (1) Upon the timely filing of a claim, the assessor shall adjust the new base year value as of the date the replacement property is acquired or the date the new construction of the replacement property is completed, whichever is later.",
     "(2) Any taxes that were levied on the replacement property prior to the filing of the claim on the basis of the replacement property’s new base year value, and any allowable annual adjustments thereto, shall be canceled or refunded to the claimant to the extent that the taxes exceed the amount that would be due when determined on the basis of the adjusted new base year value.",
     "(3) Notwithstanding Section 75.10, Chapter 3.5 (commencing with Section 75) of Part 0.5 of Division 1 shall be utilized for purposes of implementing this subdivision, including adjustments of the new base year value of replacement properties acquired prior to the sale or transfer of the qualified contaminated property.",
     "(h) This section applies only to replacement property that is acquired or newly constructed on or after January 1, 1995."]
  -- CA:74.7@RTC74.7.20034714
  | .cleanAgain =>
    ["(a) For purposes of subparagraph (B) of paragraph (1) of subdivision (i) of Section 2 of Article XIIIA of the California Constitution, “new construction” does not include the repair or replacement of a substantially damaged or destroyed structure on qualified contaminated real property where the remediation of the environmental problems required the destruction of, or resulted in substantial damage to, a structure located on that property. The repaired or replacement structure shall be similar in size, utility, and function to the original structure.",
     "(b) For purposes of this section:",
     "(1) “Substantially damaged or destroyed” means the structure sustains physical damage amounting to more than 50 percent of its full cash value immediately prior to the damage.",
     "(2) “Similar in function” means the replacement structure is subject to similar governmental restrictions, including, but not limited to, zoning.",
     "(3) “Similar in size and utility” means the size and utility of the structure are interrelated and associated with its value. A structure is similar in size and utility only to the extent that the replacement structure is, or is intended to be, used in the same manner as the substantially damaged or destroyed structure, and its full cash value does not exceed 120 percent of the full cash value of the replaced structure if that structure was not contaminated. For purposes of this paragraph:",
     "(A) A replacement structure or any portion thereof used or intended to be used for a purpose substantially different than the use made of the replaced structure, shall, to the extent of the dissimilar use, be considered not similar in utility.",
     "(B) A replacement structure or portion thereof that satisfies the use requirement but has a full cash value that exceeds 120 percent of the full cash value of the structure if that property were not contaminated, will be considered, to the extent of the excess, not similar in utility and size.",
     "(4) To the extent that replacement property, or any portion thereof, is not similar in function, size, and utility, the property, or portion thereof, shall have a new base year value determined pursuant to Section 110.1.",
     "(c) Only the owner or owners of the property substantially damaged or destroyed in the process of remediation of the contamination, whether one or more individuals, partnerships, corporations, other legal entities, or a combination thereof, shall receive property tax relief under this section.",
     "(d) In order to receive the exclusion provided for in this section, the property owner shall notify the assessor in writing that he or she intends to claim the exclusion prior to, or within 30 days of, completion of any project covered by this section. All documents necessary to support the exclusion shall be filed by the property owner with the assessor not later than six months after the completion of the property. A claimant shall not be eligible for the exclusion provided by this section unless the claimant provides to the assessor the following information:",
     "(1) Proof that the claimant did not participate in, or acquiesce to, any act or omission that rendered the real property uninhabitable or unusable, as applicable, or is related to any individual or entity that committed that act or omission.",
     "(2) Proof that the qualified contaminated property has been designated as a toxic or environmental hazard or as an environmental cleanup site by an agency of the State of California or the federal government.",
     "(3) The address and, if known, the assessor’s parcel number of the qualified contaminated property.",
     "(4) The date of the claimant’s purchase and the date of completion of new construction.",
     "(e) This section applies to new construction completed on or after January 1, 1995."]
  -- US:1091
  | .denied =>
    ["In the case of any loss claimed to have been sustained from any sale or other disposition of shares of stock or securities where it appears that, within a period beginning 30 days before the date of such sale or disposition and ending 30 days after such date, the taxpayer has acquired (by purchase or by an exchange on which the entire amount of gain or loss was recognized by law), or has entered into a contract or option so to acquire, substantially identical stock or securities, then no deduction shall be allowed under section 165 unless the taxpayer is a dealer in stock or securities and the loss is sustained in a transaction made in the ordinary course of such business. For purposes of this section, the term “stock or securities” shall, except as provided in regulations, include contracts or options to acquire or sell stock or securities.",
     "If the amount of stock or securities acquired (or covered by the contract or option to acquire) is less than the amount of stock or securities sold or otherwise disposed of, then the particular shares of stock or securities the loss from the sale or other disposition of which is not deductible shall be determined under regulations prescribed by the Secretary.",
     "If the amount of stock or securities acquired (or covered by the contract or option to acquire) is not less than the amount of stock or securities sold or otherwise disposed of, then the particular shares of stock or securities the acquisition of which (or the contract or option to acquire which) resulted in the nondeductibility of the loss shall be determined under regulations prescribed by the Secretary.",
     "If the property consists of stock or securities the acquisition of which (or the contract or option to acquire which) resulted in the nondeductibility (under this section or corresponding provisions of prior internal revenue laws) of the loss from the sale or other disposition of substantially identical stock or securities, then the basis shall be the basis of the stock or securities so sold or disposed of, increased or decreased, as the case may be, by the difference, if any, between the price at which the property was acquired and the price at which such substantially identical stock or securities were sold or otherwise disposed of.",
     "Rules similar to the rules of subsection (a) shall apply to any loss realized on the closing of a short sale of (or the sale, exchange, or termination of a securities futures contract to sell) stock or securities if, within a period beginning 30 days before the date of such closing and ending 30 days after such date—",
     "substantially identical stock or securities were sold, or",
     "another short sale of (or securities futures contracts to sell) substantially identical stock or securities was entered into.",
     "For purposes of this subsection, the term “securities futures contract” has the meaning provided by section 1234B(c).",
     "This section shall not fail to apply to a contract or option to acquire or sell stock or securities solely by reason of the fact that the contract or option settles in (or could be settled in) cash or property other than such stock or securities."]
  -- US:1092
  | .positions =>
    ["Any loss with respect to 1 or more positions shall be taken into account for any taxable year only to the extent that the amount of such loss exceeds the unrecognized gain (if any) with respect to 1 or more positions which were offsetting positions with respect to 1 or more positions from which the loss arose.",
     "Any loss which may not be taken into account under subparagraph (A) for any taxable year shall, subject to the limitations under subparagraph (A), be treated as sustained in the succeeding taxable year.",
     "In the case of any straddle which is an identified straddle—",
     "paragraph (1) shall not apply with respect to positions comprising the identified straddle,",
     "if there is any loss with respect to any position of the identified straddle, the basis of each of the offsetting positions in the identified straddle shall be increased by an amount which bears the same ratio to the loss as the unrecognized gain with respect to such offsetting position bears to the aggregate unrecognized gain with respect to all such offsetting positions,",
     "if the application of clause (ii) does not result in an increase in the basis of any offsetting position in the identified straddle, the basis of each of the offsetting positions in the identified straddle shall be increased in a manner which—",
     "is reasonable, consistent with the purposes of this paragraph, and consistently applied by the taxpayer, and",
     "results in an aggregate increase in the basis of such offsetting positions which is equal to the loss described in clause (ii), and",
     "any loss described in clause (ii) shall not otherwise be taken into account for purposes of this title.",
     "The term “identified straddle” means any straddle—",
     "which is clearly identified on the taxpayer’s records as an identified straddle before the earlier of—",
     "the close of the day on which the straddle is acquired, or",
     "such time as the Secretary may prescribe by regulations.",
     "to the extent provided by regulations, the value of each position of which (in the hands of the taxpayer immediately before the creation of the straddle) is not less than the basis of such position in the hands of the taxpayer at the time the straddle is created, and",
     "which is not part of a larger straddle.",
     "A straddle shall be treated as clearly identified for purposes of clause (i) only if such identification includes an identification of the positions in the straddle which are offsetting with respect to other positions in the straddle.",
     "Except as otherwise provided by the Secretary, rules similar to the rules of clauses (ii) and (iii) of subparagraph (A) shall apply for purposes of this paragraph with respect to any position which is, or has been, a liability or obligation.",
     "The Secretary shall prescribe such regulations or other guidance as may be necessary or appropriate to carry out the purposes of this paragraph. Such regulations or other guidance may specify the proper methods for clearly identifying a straddle as an identified straddle (and for identifying the positions comprising such straddle), the rules for the application of this section to a taxpayer which fails to comply with those identification requirements, the rules for the application of this section to a position which is or has been a liability or obligation, methods of loss allocation which satisfy the requirements of subparagraph (A)(iii), and the ordering rules in cases where a taxpayer disposes (or otherwise ceases to be the holder) of any part of any position which is part of an identified straddle.",
     "For purposes of this subsection—",
     "The term “unrecognized gain” means—",
     "in the case of any position held by the taxpayer as of the close of the taxable year, the amount of gain which would be taken into account with respect to such position if such position were sold on the last business day of such taxable year at its fair market value, and",
     "in the case of any position with respect to which, as of the close of the taxable year, gain has been realized but not recognized, the amount of gain so realized.",
     "For purposes of paragraph (2)(A)(ii), the unrecognized gain with respect to any offsetting position shall be the excess of the fair market value of the position at the time of the determination over the fair market value of the position at the time the taxpayer identified the position as a position in an identified straddle.",
     "Each taxpayer shall disclose to the Secretary, at such time and in such manner and form as the Secretary may prescribe by regulations—",
     "each position (whether or not part of a straddle) with respect to which, as of the close of the taxable year, there is unrecognized gain, and",
     "the amount of such unrecognized gain.",
     "Clause (i) shall not apply—",
     "to any position which is part of an identified straddle,",
     "to any position which, with respect to the taxpayer, is property described in paragraph (1) or (2) of section 1221(a) or to any position which is part of a hedging transaction (as defined in section 1256(e)), or",
     "with respect to any taxable year if no loss on a position (including a regulated futures contract) has been sustained during such taxable year or if the only loss sustained on such position is a loss described in subclause (II).",
     "The Secretary shall prescribe such regulations with respect to gain or loss on positions which are a part of a straddle as may be appropriate to carry out the purposes of this section and section 263(g). To the extent consistent with such purposes, such regulations shall include rules applying the principles of subsections (a) and (d) of section 1091 and of subsections (b) and (d) of section 1233.",
     "The regulations prescribed under paragraph (1) shall provide that—",
     "the taxpayer may offset gains and losses from positions which are part of mixed straddles—",
     "by straddle-by-straddle identification, or",
     "by the establishment (with respect to any class of activities) of a mixed straddle account for which gains and losses would be recognized (and offset) on a periodic basis,",
     "such offsetting will occur before the application of section 1256, and section 1256(a)(3) will only apply to net gain or net loss attributable to section 1256 contracts, and",
     "the principles of section 1233(d) shall not apply with respect to any straddle identified under clause (i)(I) or part of an account established under clause (i)(II).",
     "In the case of any mixed straddle account referred to in subparagraph (A)(i)(II)—",
     "In no event shall more than 50 percent of the net gain from such account for any taxable year be treated as long-term capital gain.",
     "In no event shall more than 40 percent of the net loss from such account for any taxable year be treated as short-term capital loss.",
     "The regulations prescribed under paragraph (1) may treat as a mixed straddle positions not described in section 1256(d)(4).",
     "The regulations prescribed under paragraph (1) shall include regulations relating to the timing and character of gains and losses in case of straddles where at least 1 position is ordinary and at least 1 position is capital.",
     "For purposes of this section—",
     "The term “straddle” means offsetting positions with respect to personal property.",
     "A taxpayer holds offsetting positions with respect to personal property if there is a substantial diminution of the taxpayer’s risk of loss from holding any position with respect to personal property by reason of his holding 1 or more other positions with respect to personal property (whether or not of the same kind).",
     "In the case of any position which is not part of an identified straddle (within the meaning of subsection (a)(2)(B)), such position shall not be treated as offsetting with respect to any position which is part of an identified straddle.",
     "For purposes of paragraph (2), 2 or more positions shall be presumed to be offsetting if—",
     "the positions are in the same personal property (whether established in such property or a contract for such property),",
     "the positions are in the same personal property, even though such property may be in a substantially altered form,",
     "the positions are in debt instruments of a similar maturity or other debt instruments described in regulations prescribed by the Secretary,",
     "the positions are sold or marketed as offsetting positions (whether or not such positions are called a straddle, spread, butterfly, or any similar name),",
     "the aggregate margin requirement for such positions is lower than the sum of the margin requirements for each such position (if held separately), or",
     "there are such other factors (or satisfaction of subjective or objective tests) as the Secretary may by regulations prescribe as indicating that such positions are offsetting.",
     "For purposes of the preceding sentence, 2 or more positions shall be treated as described in clause (i), (ii), (iii), or (vi) only if the value of 1 or more of such positions ordinarily varies inversely with the value of 1 or more other such positions.",
     "Any presumption established pursuant to subparagraph (A) may be rebutted.",
     "If—",
     "all the offsetting positions making up any straddle consist of 1 or more qualified covered call options and the stock to be purchased from the taxpayer under such options, and",
     "such straddle is not part of a larger straddle,",
     "such straddle shall not be treated as a straddle for purposes of this section and section 263(g).",
     "For purposes of subparagraph (A), the term “qualified covered call option” means any option granted by the taxpayer to purchase stock held by the taxpayer (or stock acquired by the taxpayer in connection with the granting of the option) but only if—",
     "such option is traded on a national securities exchange which is registered with the Securities and Exchange Commission or other market which the Secretary determines has rules adequate to carry out the purposes of this paragraph,",
     "such option is granted more than 30 days before the day on which the option expires,",
     "such option is not a deep-in-the-money option,",
     "such option is not granted by an options dealer (within the meaning of section 1256(g)(8)) in connection with his activity of dealing in options, and",
     "gain or loss with respect to such option is not ordinary income or loss.",
     "For purposes of subparagraph (B), the term “deep-in-the-money option” means an option having a strike price lower than the lowest qualified bench mark.",
     "Except as otherwise provided in this subparagraph, for purposes of subparagraph (C), the term “lowest qualified bench mark” means the highest available strike price which is less than the applicable stock price.",
     "In the case of an option—",
     "which is granted more than 90 days before the date on which such option expires, and",
     "with respect to which the strike price is more than $50,",
     "the lowest qualified bench mark is the second highest available strike price which is less than the applicable stock price.",
     "If—",
     "the applicable stock price is $25 or less, and",
     "but for this clause, the lowest qualified bench mark would be less than 85 percent of the applicable stock price,",
     "the lowest qualified bench mark shall be treated as equal to 85 percent of the applicable stock price.",
     "If—",
     "the applicable stock price is $150 or less, and",
     "but for this clause, the lowest qualified bench mark would be less than the applicable stock price reduced by $10,",
     "the lowest qualified bench mark shall be treated as equal to the applicable stock price reduced by $10.",
     "Subparagraph (A) shall not apply to any straddle for purposes of section 1092(a) if—",
     "the qualified covered call options referred to in such subparagraph are closed or the stock is disposed of at a loss during any taxable year,",
     "gain on disposition of the stock to be purchased from the taxpayer under such options or gains on such options are includible in gross income for a later taxable year, and",
     "such stock or option was not held by the taxpayer for 30 days or more after the closing of such options or the disposition of such stock.",
     "For purposes of the preceding sentence, the rules of paragraphs (3) and (4) of section 246(c) shall apply in determining the period for which the taxpayer holds the stock.",
     "For purposes of this paragraph, the term “strike price” means the price at which the option is exercisable.",
     "For purposes of subparagraph (D), the term “applicable stock price” means, with respect to any stock for which an option has been granted—",
     "the closing price of such stock on the most recent day on which such stock was traded before the date on which such option was granted, or",
     "the opening price of such stock on the day on which such option was granted, but only if such price is greater than 110 percent of the price determined under clause (i).",
     "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out the purposes of this paragraph. Such regulations may include modifications to the provisions of this paragraph which are appropriate to take account of changes in the practices of option exchanges or to prevent the use of options for tax avoidance purposes.",
     "For purposes of this section—",
     "The term “personal property” means any personal property of a type which is actively traded.",
     "The term “position” means an interest (including a futures or forward contract or option) in personal property.",
     "For purposes of paragraph (1)—",
     "In the case of stock, the term “personal property” includes stock only if—",
     "such stock is of a type which is actively traded and at least 1 of the positions offsetting such stock is a position with respect to such stock or substantially similar or related property, or",
     "such stock is of a corporation formed or availed of to take positions in personal property which offset positions taken by any shareholder.",
     "For purposes of determining whether subsection (e) applies to any transaction with respect to stock described in subparagraph (A)(ii), all includible corporations of an affiliated group (within the meaning of section 1504(a)) shall be treated as 1 taxpayer.",
     "In determining whether 2 or more positions are offsetting, the taxpayer shall be treated as holding any position held by a related person.",
     "For purposes of subparagraph (A), a person is a related person to the taxpayer if with respect to any period during which a position is held by such person, such person—",
     "is the spouse of the taxpayer, or",
     "files a consolidated return (within the meaning of section 1501) with the taxpayer for any taxable year which includes a portion of such period.",
     "If part or all of the gain or loss with respect to a position held by a partnership, trust, or other entity would properly be taken into account for purposes of this chapter by a taxpayer, then, except to the extent otherwise provided in regulations, such position shall be treated as held by the taxpayer.",
     "In the case of a straddle at least 1 (but not all) of the positions of which are section 1256 contracts, the provisions of this section shall apply to any section 1256 contract and any other position making up such straddle.",
     "For purposes of subsection (a)(2) (relating to identified straddles), subparagraph (A) and section 1256(a)(4) shall not apply to a straddle all of the offsetting positions of which consist of section 1256 contracts.",
     "The term “section 1256 contract” has the meaning given such term by section 1256(b).",
     "For purposes of paragraph (2), an obligor’s interest in a nonfunctional currency denominated debt obligation is treated as a position in the nonfunctional currency.",
     "For purposes of paragraph (1), foreign currency for which there is an active interbank market is presumed to be actively traded.",
     "For purposes of subsection (a), if a taxpayer settles a position which is part of a straddle by delivering property to which the position relates (and such position, if terminated, would result in a realization of a loss), then such taxpayer shall be treated as if such taxpayer—",
     "terminated the position for its fair market value immediately before the settlement, and",
     "sold the property so delivered by the taxpayer at its fair market value.",
     "This section shall not apply in the case of any hedging transaction (as defined in section 1256(e)).",
     "If a taxpayer holds any stock and grants a qualified covered call option to purchase such stock with a strike price less than the applicable stock price—",
     "Any loss with respect to such option shall be treated as long-term capital loss if, at the time such loss is realized, gain on the sale or exchange of such stock would be treated as long-term capital gain.",
     "The holding period of such stock shall not include any period during which the taxpayer is the grantor of such option.",
     "For provision requiring capitalization of certain interest and carrying charges where there is a straddle, see section 263(g)."]
  -- CA:24998@RTC24998.19881186
  | .corporateLoss =>
    ["The provisions of Sections 1091 and 1092 of the Internal Revenue Code, relating to loss from wash sales of stock or securities, and straddles, respectively, shall be applicable for purposes of this part."]
  -- CA:24905@RTC24905.199387779
  | .fxCompany =>
    ["(a) Section 988 of the Internal Revenue Code, relating to treatment of certain foreign currency transactions, shall apply, except as otherwise provided.",
     "(b) Section 988(a)(3) of the Internal Revenue Code, relating to source, shall not apply."]
  -- CA:24905.5@RTC24905.5.2000862199
  | .mark =>
    ["For each taxable year beginning on or after January 1, 1997, the amendments made to Section 988 of the Internal Revenue Code by Section 13223 of the Revenue Reconciliation Act of 1993 (P.L. 103-66), relating to mark to market accounting method for securities dealers, shall apply."]
  -- CA:24966@RTC24966.1990134934.3
  | .acquiredDividend =>
    ["(a) The basis in stock purchased shall be reduced by the nontaxed portion of any extraordinary dividend received as provided in Section 1059 of the Internal Revenue Code, except as otherwise provided in this section.",
     "(b) The reduction described in Section 1059(b)(2)(B) of the Internal Revenue Code shall be the amount determined under Section 24402.",
     "(c) Reference to Section 301 of the Internal Revenue Code shall be reference to Sections 24451 to 24454, inclusive.",
     "(d) Reference to Section 301(b)(2) of the Internal Revenue Code shall be reference to subdivision (b) of Section 24452.",
     "(e) Reference to Section 301(c)(2) of the Internal Revenue Code shall be reference to subdivision (b) of Section 24453."]
  -- CA:24402@RTC24402.2000862154
  | .historicalDividend =>
    ["(a) A portion of the dividends received during the taxable year declared from income which has been included in the measure of the taxes imposed under Chapter 2 (commencing with Section 23101), Chapter 2.5 (commencing with Section 23400), or Chapter 3 (commencing with Section 23501) upon the taxpayer declaring the dividends.",
     "(b) The portion of dividends which may be deducted under this section shall be as follows:",
     "(1) In the case of any dividend described in subdivision (a), received from a “more than 50 percent owned corporation,” 100 percent.",
     "(2) In the case of any dividend described in subdivision (a), received from a “20 percent owned corporation,” 80 percent.",
     "(3) In the case of any dividend described in subdivision (a), received from a corporation that is less than 20 percent owned, 70 percent.",
     "(c) For purposes of this section:",
     "(1) The term “more than 50 percent owned corporation” means any corporation if more than 50 percent of the stock of that corporation (by vote and value) is owned by the taxpayer. For purposes of the preceding sentence, stock described in Section 1504(a)(4) of the Internal Revenue Code shall not be taken into account.",
     "(2) The term “20 percent owned corporation” means any corporation if 20 percent or more of the stock of that corporation (by vote and value) is owned by the taxpayer. For purposes of the preceding sentence, stock described in Section 1504(a)(4) of the Internal Revenue Code shall not be taken into account.",
     "(d) (1) No deduction shall be allowed under this section in respect of any dividend on any share of stock:",
     "(A) which is held by the taxpayer for 45 days or less during the 90-day period beginning on the date which is 45 days before the date on which the share becomes ex-dividend with respect to that dividend, or",
     "(B) to the extent that the taxpayer is under an obligation (whether pursuant to a short sale or otherwise) to make related payments with respect to positions in substantially similar or related property.",
     "(2) In the case of stock having preference in dividends, if the taxpayer receives dividends with respect to that stock which are attributable to a period or periods aggregating in excess of 366 days, subparagraph (A) of paragraph (1) shall be applied as follows:",
     "(A) By substituting “90 days” for “45 days” in each place it appears.",
     "(B) By substituting “180-day period” for “90-day period.”",
     "(3) For purposes of this subdivision, in determining the period for which the taxpayer has held any share of stock:",
     "(A) the day of disposition, but not the day of acquisition, shall be taken into account, and",
     "(B) Section 1223(4) of the Internal Revenue Code shall not apply.",
     "(4) Section 246(c)(4) of the Internal Revenue Code, relating to the holding period reduced for periods where risk of loss diminished, shall apply, except as otherwise provided.",
     "(e) (1) The amendments made by the act adding this subdivision shall apply to dividends received or accrued after the 30th day after the date of the enactment of the act adding this subdivision.",
     "(2) The amendments made by the act adding this subdivision shall not apply to dividends received or accrued during the two-year period beginning on the date of the enactment of the act adding this subdivision if:",
     "(A) the dividend is paid with respect to stock held by the taxpayer on January 1, 1998 and all times thereafter until the dividend is received,",
     "(B) that stock is continuously subject to a position described in Section 246(c)(4) of the Internal Revenue Code on January 1, 1998, and all times thereafter until the dividend is received, and",
     "(C) that stock and position are clearly identified in the taxpayer’s records within 30 days after the date of the enactment of the act adding this subdivision.",
     "(3) Stock shall not be treated as meeting the requirement of subparagraph (B) of paragraph (2) if the position is sold, closed, or otherwise terminated and reestablished."]
  -- US:243
  | .deduction =>
    ["In the case of a corporation, there shall be allowed as a deduction an amount equal to the following percentages of the amount received as dividends from a domestic corporation which is subject to taxation under this chapter:",
     "50 percent, in the case of dividends other than dividends described in paragraph (2) or (3);",
     "100 percent, in the case of dividends received by a small business investment company operating under the Small Business Investment Act of 1958 ( 15 U.S.C. 661 and following); and",
     "100 percent, in the case of qualifying dividends (as defined in subsection (b)(1)).",
     "For purposes of this section, the term “qualifying dividend” means any dividend received by a corporation—",
     "if at the close of the day on which such dividend is received, such corporation is a member of the same affiliated group as the corporation distributing such dividend, and",
     "if such dividend is distributed out of the earnings and profits of a taxable year of the distributing corporation which ends after December 31, 1963 , and on each day of which the distributing corporation and the corporation receiving the dividend were members of such affiliated group.",
     "For purposes of this subsection:",
     "The term “affiliated group” has the meaning given such term by section 1504(a), except that for such purposes sections 1504(b)(2) and 1504(c) shall not apply.",
     "The requirements of paragraph (1)(A) shall not be treated as being met with respect to any dividend received by a corporation if, for any taxable year which includes the day on which such dividend is received—",
     "1 or more members of the affiliated group referred to in paragraph (1)(A) choose to any extent to take the benefits of section 901, and",
     "1 or more other members of such group claim to any extent a deduction for taxes otherwise creditable under section 901.",
     "In the case of an affiliated group which includes 1 or more insurance companies under section 801, no dividend by any member of such group shall be treated as a qualifying dividend unless an election under this paragraph is in effect for the taxable year in which the dividend is received. The preceding sentence shall not apply in the case of a dividend described in paragraph (1)(B)(ii).",
     "If an election under this paragraph is in effect with respect to any affiliated group—",
     "part II of subchapter B of chapter 6 (relating to certain controlled corporations) shall be applied with respect to the members of such group without regard to sections 1563(a)(4) and 1563(b)(2)(D), and",
     "for purposes of this subsection, a distribution by any member of such group which is subject to tax under section 801 shall not be treated as a qualifying dividend if such distribution is out of earnings and profits for a taxable year for which an election under this paragraph is not effective and for which such distributing corporation was not a component member of a controlled group of corporations within the meaning of section 1563 solely by reason of section 1563(b)(2)(D).",
     "An election under this paragraph shall be made by the common parent of the affiliated group and at such time and in such manner as the Secretary shall by regulations prescribe. Any such election shall be binding on all members of such group and may be revoked only with the consent of the Secretary.",
     "In the case of any dividend received from a 20-percent owned corporation, subsection (a)(1) shall be applied by substituting “65 percent” for “50 percent”.",
     "For purposes of this section, the term “20-percent owned corporation” means any corporation if 20 percent or more of the stock of such corporation (by vote and value) is owned by the taxpayer. For purposes of the preceding sentence, stock described in section 1504(a)(4) shall not be taken into account.",
     "For purposes of subsection (a)—",
     "Any amount allowed as a deduction under section 591 (relating to deduction for dividends paid by mutual savings banks, etc.) shall not be treated as a dividend.",
     "A dividend received from a regulated investment company shall be subject to the limitations prescribed in section 854.",
     "Any dividend received from a real estate investment trust which, for the taxable year of the trust in which the dividend is paid, qualifies under part II of subchapter M (section 856 and following) shall not be treated as a dividend.",
     "For purposes of subsection (a) and for purposes of section 245, any dividend from a foreign corporation from earnings and profits accumulated by a domestic corporation during a period with respect to which such domestic corporation was subject to taxation under this chapter (or corresponding provisions of prior law) shall be treated as a dividend from a domestic corporation which is subject to taxation under this chapter."]
  -- US:301
  | .distributed =>
    ["Except as otherwise provided in this chapter, a distribution of property (as defined in section 317(a)) made by a corporation to a shareholder with respect to its stock shall be treated in the manner provided in subsection (c).",
     "For purposes of this section, the amount of any distribution shall be the amount of money received, plus the fair market value of the other property received.",
     "The amount of any distribution determined under paragraph (1) shall be reduced (but not below zero) by—",
     "the amount of any liability of the corporation assumed by the shareholder in connection with the distribution, and",
     "the amount of any liability to which the property received by the shareholder is subject immediately before, and immediately after, the distribution.",
     "For purposes of this section, fair market value shall be determined as of the date of the distribution.",
     "In the case of a distribution to which subsection (a) applies—",
     "That portion of the distribution which is a dividend (as defined in section 316) shall be included in gross income.",
     "That portion of the distribution which is not a dividend shall be applied against and reduce the adjusted basis of the stock.",
     "Except as provided in subparagraph (B), that portion of the distribution which is not a dividend, to the extent that it exceeds the adjusted basis of the stock, shall be treated as gain from the sale or exchange of property.",
     "That portion of the distribution which is not a dividend, to the extent that it exceeds the adjusted basis of the stock and to the extent that it is out of increase in value accrued before March 1, 1913 , shall be exempt from tax.",
     "The basis of property received in a distribution to which subsection (a) applies shall be the fair market value of such property.",
     "Except to the extent otherwise provided in regulations, solely for purposes of determining the taxable income of any 20 percent corporate shareholder (and its adjusted basis in the stock of the distributing corporation), section 312 shall be applied with respect to the distributing corporation as if it did not contain subsections (k) and (n) thereof.",
     "For purposes of this subsection, the term “20 percent corporate shareholder” means, with respect to any distribution, any corporation which owns (directly or through the application of section 318)—",
     "stock in the corporation making the distribution possessing at least 20 percent of the total combined voting power of all classes of stock entitled to vote, or",
     "at least 20 percent of the total value of all stock of the distributing corporation (except nonvoting stock which is limited and preferred as to dividends),",
     "but only if, but for this subsection, the distributee corporation would be entitled to a deduction under section 243 or 245 with respect to such distribution.",
     "The reference in paragraph (1) to subsection (n) of section 312 shall be treated as not including a reference to paragraph (7) of such subsection.",
     "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out the purposes of this subsection.",
     "For distributions in redemption of stock, see section 302.",
     "For distributions in complete liquidation, see part II (sec. 331 and following).",
     "For distributions in corporate organizations and reorganizations, see part III (sec. 351 and following).",
     "For taxation of dividends received by individuals at capital gain rates, see section 1(h)(11)."]
  -- CA:24452@RTC24452.202623643
  | .differentTest =>
    ["Section 301(e)(2) of the Internal Revenue Code, relating to 20 percent corporate shareholders, is modified to refer to Section 24402 in lieu of Sections 243 and 245 of the Internal Revenue Code."]
  -- US:1059
  | .specialAmount =>
    ["If any corporation receives any extraordinary dividend with respect to any share of stock and such corporation has not held such stock for more than 2 years before the dividend announcement date—",
     "The basis of such corporation in such stock shall be reduced (but not below zero) by the nontaxed portion of such dividends.",
     "If the nontaxed portion of such dividends exceeds such basis, such excess shall be treated as gain from the sale or exchange of such stock for the taxable year in which the extraordinary dividend is received.",
     "For purposes of this section—",
     "The nontaxed portion of any dividend is the excess (if any) of—",
     "the amount of such dividend, over",
     "the taxable portion of such dividend.",
     "The taxable portion of any dividend is—",
     "the portion of such dividend includible in gross income, reduced by",
     "the amount of any deduction allowable with respect to such dividend under section 243 1 1 So in original. Probably should be followed by a comma. 245, or 245A.",
     "For purposes of this section—",
     "The term “extraordinary dividend” means any dividend with respect to a share of stock if the amount of such dividend equals or exceeds the threshold percentage of the taxpayer’s adjusted basis in such share of stock.",
     "The term “threshold percentage” means—",
     "5 percent in the case of stock which is preferred as to dividends, and",
     "10 percent in the case of any other stock.",
     "All dividends—",
     "which are received by the taxpayer (or a person described in subparagraph (C)) with respect to any share of stock, and",
     "which have ex-dividend dates within the same period of 85 consecutive days,",
     "shall be treated as 1 dividend.",
     "All dividends—",
     "which are received by the taxpayer (or a person described in subparagraph (C)) with respect to any share of stock, and",
     "which have ex-dividend dates during the same period of 365 consecutive days,",
     "shall be treated as extraordinary dividends if the aggregate of such dividends exceeds 20 percent of the taxpayer’s adjusted basis in such stock (determined without regard to this section).",
     "In the case of any stock, a person is described in this subparagraph if—",
     "the basis of such stock in the hands of such person is determined in whole or in part by reference to the basis of such stock in the hands of the taxpayer, or",
     "the basis of such stock in the hands of the taxpayer is determined in whole or in part by reference to the basis of such stock in the hands of such person.",
     "If the taxpayer establishes to the satisfaction of the Secretary the fair market value of any share of stock as of the day before the ex-dividend date, the taxpayer may elect to apply paragraphs (1) and (3) by substituting such value for the taxpayer’s adjusted basis.",
     "For purposes of this section—",
     "Any reduction in basis under subsection (a)(1) shall be treated as occurring at the beginning of the ex-dividend date of the extraordinary dividend to which the reduction relates.",
     "To the extent any dividend consists of property other than cash, the amount of such dividend shall be treated as the fair market value of such property (as of the date of the distribution) reduced as provided in section 301(b)(2).",
     "For purposes of determining the holding period of stock under subsection (a), rules similar to the rules of paragraphs (3) and (4) of section 246(c) shall apply and there shall not be taken into account any day which is more than 2 years after the date on which such share becomes ex-dividend.",
     "The term “ex-dividend date” means the date on which the share of stock becomes ex-dividend.",
     "The term “dividend announcement date” means, with respect to any dividend, the date on which the corporation declares, announces, or agrees to the amount or payment of such dividend, whichever is the earliest.",
     "Subsection (a) shall not apply to any extraordinary dividend with respect to any share of stock of a corporation if—",
     "such stock was held by the taxpayer during the entire period such corporation was in existence, and",
     "except as provided in regulations, no earnings and profits of such corporation were attributable to transfers of property from (or earnings and profits of) a corporation which is not a qualified corporation.",
     "For purposes of subparagraph (A), the term “qualified corporation” means any corporation (including a predecessor corporation)—",
     "with respect to which the taxpayer holds directly or indirectly during the entire period of such corporation’s existence at least the same ownership interest as the taxpayer holds in the corporation distributing the extraordinary dividend, and",
     "which has no earnings and profits—",
     "which were earned by, or",
     "which are attributable to gain on property which accrued during a period the corporation holding the property was,",
     "a corporation not described in clause (i).",
     "This paragraph shall not apply to any extraordinary dividend to the extent such application is inconsistent with the purposes of this section.",
     "Except as otherwise provided in regulations—",
     "In the case of any redemption of stock—",
     "which is part of a partial liquidation (within the meaning of section 302(e)) of the redeeming corporation,",
     "which is not pro rata as to all shareholders, or",
     "which would not have been treated (in whole or in part) as a dividend if—",
     "any options had not been taken into account under section 318(a)(4), or",
     "section 304(a) had not applied,",
     "any amount treated as a dividend with respect to such redemption shall be treated as an extraordinary dividend to which paragraphs (1) and (2) of subsection (a) apply without regard to the period the taxpayer held such stock. In the case of a redemption described in clause (iii), only the basis in the stock redeemed shall be taken into account under subsection (a).",
     "An exchange described in section 356 which is treated as a dividend shall be treated as a redemption of stock for purposes of applying subparagraph (A).",
     "Except as provided in regulations, the term “extraordinary dividend” does not include any qualifying dividend (within the meaning of section 243).",
     "Subparagraph (A) shall not apply to any portion of a dividend which is attributable to earnings and profits which—",
     "were earned by a corporation during a period it was not a member of the affiliated group, or",
     "are attributable to gain on property which accrued during a period the corporation holding the property was not a member of the affiliated group.",
     "In the case of 1 or more qualified preferred dividends with respect to any share of stock—",
     "this section shall not apply to such dividends if the taxpayer holds such stock for more than 5 years, and",
     "if the taxpayer disposes of such stock before it has been held for more than 5 years, the aggregate reduction under subsection (a)(1) with respect to such dividends shall not be greater than the excess (if any) of—",
     "the qualified preferred dividends paid with respect to such stock during the period the taxpayer held such stock, over",
     "the qualified preferred dividends which would have been paid during such period on the basis of the stated rate of return.",
     "For purposes of this paragraph—",
     "The actual rate of return shall be the rate of return for the period for which the taxpayer held the stock, determined—",
     "by only taking into account dividends during such period, and",
     "by using the lesser of the adjusted basis of the taxpayer in such stock or the liquidation preference of such stock.",
     "The stated rate of return shall be the annual rate of the qualified preferred dividend payable with respect to any share of stock (expressed as a percentage of the amount described in clause (i)(II)).",
     "For purposes of this paragraph—",
     "The term “qualified preferred dividend” means any fixed dividend payable with respect to any share of stock which—",
     "provides for fixed preferred dividends payable not less frequently than annually, and",
     "is not in arrears as to dividends at the time the taxpayer acquires the stock.",
     "Such term shall not include any dividend payable with respect to any share of stock if the actual rate of return on such stock exceeds 15 percent.",
     "In determining the holding period for purposes of subparagraph (A)(ii), subsection (d)(3) shall be applied by substituting “5 years” for “2 years”.",
     "Any dividend with respect to disqualified preferred stock shall be treated as an extraordinary dividend to which paragraphs (1) and (2) of subsection (a) apply without regard to the period the taxpayer held the stock.",
     "For purposes of this subsection, the term “disqualified preferred stock” means any stock which is preferred as to dividends if—",
     "when issued, such stock has a dividend rate which declines (or can reasonably be expected to decline) in the future,",
     "the issue price of such stock exceeds its liquidation rights or its stated redemption price, or",
     "such stock is otherwise structured—",
     "to avoid the other provisions of this section, and",
     "to enable corporate shareholders to reduce tax through a combination of dividend received deductions and loss on the disposition of the stock.",
     "The Secretary shall prescribe such regulations as may be appropriate to carry out the purposes of this section, including regulations—",
     "providing for the application of this section in the case of stock dividends, stock splits, reorganizations, and other similar transactions, in the case of stock held by pass-thru entities, and in the case of consolidated groups, and",
     "providing that the rules of subsection (f) shall apply in the case of stock which is not preferred as to dividends in cases where stock is structured to avoid the purposes of this section."]
  -- US:1013
  | .merchandise =>
    ["If the property should have been included in the last inventory, the basis shall be the last inventory value thereof."]
  -- CA:24913@RTC24913.1955938
  | .stateInventory =>
    ["If the property should have been included in the last inventory, the basis shall be the last inventory value thereof."]
  -- US:1021
  | .soldContract =>
    ["In case of the sale of an annuity contract, the adjusted basis shall in no case be less than zero."]
  -- US:1023
  | .reductions =>
    ["For certain distributions by a corporation which are applied in reduction of basis of stock, see section 301(c)(2).",
     "For basis in case of construction of new vessels, see chapter 533 of title 46, United States Code."]
  -- US:1063
  | .vessel =>
    ["For nonrecognition of gain in connection with the transfer of obsolete vessels to the Maritime Administration under chapter 573 of title 46, United States Code, see section 57307 of title 46 .",
     "For recognition of gain or loss in connection with the construction of new vessels, see chapter 533 of title 46, United States Code."]
  -- US:1055
  | .landRent =>
    ["For purposes of this subtitle—",
     "a redeemable ground rent shall be treated as being in the nature of a mortgage, and",
     "real property held subject to liabilities under a redeemable ground rent shall be treated as held subject to liabilities under a mortgage.",
     "Subsection (a) shall take effect on the day after the date of the enactment of this section and shall apply with respect to taxable years ending after such date of enactment.",
     "In determining the basis of real property held subject to liabilities under a redeemable ground rent, subsection (a) shall apply whether such real property was acquired before or after the enactment of this section.",
     "In the case of a redeemable ground rent reserved or created on or before the date of the enactment of this section in connection with a transfer of the right to hold real property subject to liabilities under such ground rent, the basis of such ground rent after such date in the hands of the person who reserved or created the ground rent shall be the amount taken into account in respect of such ground rent for Federal income tax purposes as consideration for the disposition of such real property. If no such amount was taken into account, such basis shall be determined as if this section had not been enacted.",
     "For purposes of this subtitle, the term “redeemable ground rent” means only a ground rent with respect to which—",
     "there is a lease of land which is assignable by the lessee without the consent of the lessor and which (together with periods for which the lease may be renewed at the option of the lessee) is for a term in excess of 15 years,",
     "the leaseholder has a present or future right to terminate, and to acquire the entire interest of the lessor in the land, by payment of a determined or determinable amount, which right exists by virtue of State or local law and not because of any private agreement or privately created condition, and",
     "the lessor’s interest in the land is primarily a security interest to protect the rental payments to which the lessor is entitled under the lease.",
     "For treatment of rentals under redeemable ground rents as interest, see section 163(c)."]
  -- US:1058
  | .lending =>
    ["In the case of a taxpayer who transfers securities (as defined in section 1236(c)) pursuant to an agreement which meets the requirements of subsection (b), no gain or loss shall be recognized on the exchange of such securities by the taxpayer for an obligation under such agreement, or on the exchange of rights under such agreement by that taxpayer for securities identical to the securities transferred by that taxpayer.",
     "In order to meet the requirements of this subsection, an agreement shall—",
     "provide for the return to the transferor of securities identical to the securities transferred;",
     "require that payments shall be made to the transferor of amounts equivalent to all interest, dividends, and other distributions which the owner of the securities is entitled to receive during the period beginning with the transfer of the securities by the transferor and ending with the transfer of identical securities back to the transferor;",
     "not reduce the risk of loss or opportunity for gain of the transferor of the securities in the securities transferred; and",
     "meet such other requirements as the Secretary may by regulation prescribe.",
     "Property acquired by a taxpayer described in subsection (a), in a transaction described in that subsection, shall have the same basis as the property transferred by that taxpayer."]
  -- US:1059A
  | .imports =>
    ["If any property is imported into the United States in a transaction (directly or indirectly) between related persons (within the meaning of section 482), the amount of any costs—",
     "which are taken into account in computing the basis or inventory cost of such property by the purchaser, and",
     "which are also taken into account in computing the customs value of such property,",
     "shall not, for purposes of computing such basis or inventory cost for purposes of this chapter, be greater than the amount of such costs taken into account in computing such customs value.",
     "For purposes of this section—",
     "The term “customs value” means the value taken into account for purposes of determining the amount of any customs duties or any other duties which may be imposed on the importation of any property.",
     "Except as provided in regulations, the term “import” means the entering, or withdrawal from warehouse, for consumption."]
  -- CA:24966.1@RTC24966.1.199387785
  | .stateImports =>
    ["Section 1059A of the Internal Revenue Code, relating to limitation on taxpayer’s basis or inventory cost in property imported from related persons, shall apply, except as otherwise provided."]
  -- US:1060
  | .businessSale =>
    ["In the case of any applicable asset acquisition, for purposes of determining both—",
     "the transferee’s basis in such assets, and",
     "the gain or loss of the transferor with respect to such acquisition,",
     "the consideration received for such assets shall be allocated among such assets acquired in such acquisition in the same manner as amounts are allocated to assets under section 338(b)(5). If in connection with an applicable asset acquisition, the transferee and transferor agree in writing as to the allocation of any consideration, or as to the fair market value of any of the assets, such agreement shall be binding on both the transferee and transferor unless the Secretary determines that such allocation (or fair market value) is not appropriate.",
     "Under regulations, the transferor and transferee in an applicable asset acquisition shall, at such times and in such manner as may be provided in such regulations, furnish to the Secretary the following information:",
     "The amount of the consideration received for the assets which is allocated to section 197 intangibles.",
     "Any modification of the amount described in paragraph (1).",
     "Any other information with respect to other assets transferred in such acquisition as the Secretary deems necessary to carry out the provisions of this section.",
     "For purposes of this section, the term “applicable asset acquisition” means any transfer (whether directly or indirectly)—",
     "of assets which constitute a trade or business, and",
     "with respect to which the transferee’s basis in such assets is determined wholly by reference to the consideration paid for such assets.",
     "A transfer shall not be treated as failing to be an applicable asset acquisition merely because section 1031 applies to a portion of the assets transferred.",
     "In the case of a distribution of partnership property or a transfer of an interest in a partnership—",
     "the rules of subsection (a) shall apply but only for purposes of determining the value of section 197 intangibles for purposes of applying section 755, and",
     "if section 755 applies, such distribution or transfer (as the case may be) shall be treated as an applicable asset acquisition for purposes of subsection (b).",
     "If—",
     "a person who is a 10-percent owner with respect to any entity transfers an interest in such entity, and",
     "in connection with such transfer, such owner (or a related person) enters into an employment contract, covenant not to compete, royalty or lease agreement, or other agreement with the transferee,",
     "such owner and the transferee shall, at such time and in such manner as the Secretary may prescribe, furnish such information as the Secretary may require.",
     "For purposes of this subsection—",
     "The term “10-percent owner” means, with respect to any entity, any person who holds 10 percent or more (by value) of the interests in such entity immediately before the transfer.",
     "Section 318 shall apply in determining ownership of stock in a corporation. Similar principles shall apply in determining the ownership of interests in any other entity.",
     "For purposes of this subsection, the term “related person” means any person who is related (within the meaning of section 267(b) or 707(b)(1)) to the 10-percent owner.",
     "For provisions relating to penalties for failure to file a return required by this section, see section 6721."]
  -- CA:24966.2@RTC24966.2.199387786
  | .stateSale =>
    ["Section 1060 of the Internal Revenue Code, relating to special allocation rules for certain asset acquisitions, shall apply, except as otherwise provided."]
  -- US:1043
  | .divested =>
    ["If an eligible person sells any property pursuant to a certificate of divestiture, at the election of the taxpayer, gain from such sale shall be recognized only to the extent that the amount realized on such sale exceeds the cost (to the extent not previously taken into account under this subsection) of any permitted property purchased by the taxpayer during the 60-day period beginning on the date of such sale.",
     "For purposes of this section—",
     "The term “eligible person” means—",
     "an officer or employee of the executive branch, or a judicial officer, of the Federal Government, but does not mean a special Government employee as defined in section 202 of title 18 , United States Code, and",
     "any spouse or minor or dependent child whose ownership of any property is attributable under any statute, regulation, rule, judicial canon, or executive order referred to in paragraph (2) to a person referred to in subparagraph (A).",
     "The term “certificate of divestiture” means any written determination—",
     "that states that divestiture of specific property is reasonably necessary to comply with any Federal conflict of interest statute, regulation, rule, judicial canon, or executive order (including section 208 of title 18 , United States Code), or requested by a congressional committee as a condition of confirmation,",
     "that has been issued by the President or the Director of the Office of Government Ethics, in the case of executive branch officers or employees, or by the Judicial Conference of the United States (or its designee), in the case of judicial officers, and",
     "that identifies the specific property to be divested.",
     "The term “permitted property” means any obligation of the United States or any diversified investment fund approved by regulations issued by the Office of Government Ethics.",
     "The taxpayer shall be considered to have purchased any permitted property if, but for subsection (c), the unadjusted basis of such property would be its cost within the meaning of section 1012.",
     "For purposes of this section, the trustee of a trust shall be treated as an eligible person with respect to property which is held in the trust if—",
     "any person referred to in paragraph (1)(A) has a beneficial interest in the principal or income of the trust, or",
     "any person referred to in paragraph (1)(B) has a beneficial interest in the principal or income of the trust and such interest is attributable under any statute, regulation, rule, judicial canon, or executive order referred to in paragraph (2) to a person referred to in paragraph (1)(A).",
     "The term “judicial officer” means the Chief Justice of the United States, the Associate Justices of the Supreme Court, and the judges of the United States courts of appeals, United States district courts, including the district courts in Guam, the Northern Mariana Islands, and the Virgin Islands, Court of Appeals for the Federal Circuit, Court of International Trade, Tax Court, Court of Federal Claims, Court of Appeals for Veterans Claims, United States Court of Appeals for the Armed Forces, and any court created by Act of Congress, the judges of which are entitled to hold office during good behavior.",
     "If gain from the sale of any property is not recognized by reason of subsection (a), such gain shall be applied to reduce (in the order acquired) the basis for determining gain or loss of any permitted property which is purchased by the taxpayer during the 60-day period described in subsection (a)."]
  -- US:1062
  | .agriculture =>
    ["In the case of gain from the sale or exchange of qualified farmland property to a qualified farmer, at the election of the taxpayer, the portion of the net income tax of such taxpayer for the taxable year of the sale or exchange which is equal to the applicable net tax liability shall be paid in 4 equal installments.",
     "If an election is made under subsection (a), the first installment shall be paid on the due date (determined without regard to any extension of time for filing the return) for the return of tax for the taxable year in which the sale or exchange occurs and each succeeding installment shall be paid on the due date (as so determined) for the return of tax for the taxable year following the taxable year with respect to which the preceding installment was made.",
     "If there is an addition to tax for failure to timely pay any installment required under this section, then the unpaid portion of all remaining installments shall be due on the date of such failure.",
     "In the case of an individual, if the individual dies, then the unpaid portion of all remaining installment shall be paid on the due date for the return of tax for the taxable year in which the taxpayer dies.",
     "In the case of a taxpayer which is a C corporation, trust, or estate, if there is a liquidation or sale of substantially all the assets of the taxpayer (including in a title 11 or similar case), a cessation of business by the taxpayer (in the case of a C corporation), or any similar circumstance, then the unpaid portion of all remaining installments shall be due on the date of such event (or in the case of a title 11 or similar case, the day before the petition is filed). The preceding sentence shall not apply to the sale of substantially all the assets of a taxpayer to a buyer if such buyer enters into an agreement with the Secretary under which such buyer is liable for the remaining installments due under this subsection in the same manner as if such buyer were the taxpayer.",
     "If an election is made under subsection (a) to pay the applicable net tax liability in installments and a deficiency has been assessed with respect to such applicable net tax liability, the deficiency shall be prorated to the installments payable under subsection (a). The part of the deficiency so prorated to any installment the date for payment of which has not arrived shall be collected at the same time as, and as a part of, such installment. The part of the deficiency so prorated to any installment the date for payment of which has arrived shall be paid upon notice and demand from the Secretary. This section shall not apply if the deficiency is due to negligence, to intentional disregard of rules and regulations, or to fraud with intent to evade tax.",
     "Any election under subsection (a) shall be made not later than the due date for the return of tax for the taxable year described in subsection (a).",
     "In the case of a sale or exchange described in subsection (a) by a partnership or S corporation, the election under subsection (a) shall be made at the partner or shareholder level. The Secretary may prescribe such regulations or other guidance as necessary to carry out the purposes of this paragraph.",
     "For purposes of this section—",
     "The applicable net tax liability with respect to the sale or exchange of any property described in subsection (a) is the excess (if any) of—",
     "such taxpayer’s net income tax for the taxable year, over",
     "such taxpayer’s net income tax for such taxable year determined without regard to any gain recognized from the sale or exchange of such property.",
     "The term “net income tax” means the regular tax liability reduced by the credits allowed under subparts A, B, and D of part IV of subchapter A.",
     "The term “qualified farmland property” means real property located in the United States—",
     "which—",
     "has been used by the taxpayer as a farm for farming purposes, or",
     "leased by the taxpayer to a qualified farmer for farming purposes,",
     "during substantially all of the 10-year period ending on the date of the qualified sale or exchange, and",
     "which is subject to a covenant or other legally enforceable restriction which prohibits the use of such property other than as a farm for farming purposes for any period before the date that is 10 years after the date of the sale or exchange described in subsection (a).",
     "For purposes of clause (i), property which is used or leased by a partnership or S corporation in a manner described in such clause shall be treated as used or leased in such manner by each person who holds a direct or indirect interest in such partnership or S corporation.",
     "The terms “farm” and “farming purposes” have the respective meanings given such terms under section 2032A(e).",
     "The term “qualified farmer” means any individual who is actively engaged in farming (within the meaning of subsections (b) and (c) of section 1001 of the Food Security Act of 1986 1 1 See References in Text note below. ( 7 U.S.C. 1308–1(b) and (c))).",
     "A taxpayer making an election under subsection (a) shall include with the return for the taxable year of the sale or exchange described in subsection (a) a copy of the covenant or other legally enforceable restriction described in subsection (d)(2)(A)(ii)."]
  -- US:1016
  | .adjustments =>
    ["Proper adjustment in respect of the property shall in all cases be made—",
     "for expenditures, receipts, losses, or other items, properly chargeable to capital account, but no such adjustment shall be made—",
     "for—",
     "taxes or other carrying charges described in section 266; or",
     "expenditures described in section 173 (relating to circulation expenditures),",
     "for which deductions have been taken by the taxpayer in determining taxable income for the taxable year or prior taxable years; or",
     "for mortality, expense, or other reasonable charges incurred under an annuity or life insurance contract;",
     "in respect of any period since February 28, 1913 , for exhaustion, wear and tear, obsolescence, amortization, and depletion, to the extent of the amount—",
     "allowed as deductions in computing taxable income under this subtitle or prior income tax laws, and",
     "resulting (by reason of the deductions so allowed) in a reduction for any taxable year of the taxpayer’s taxes under this subtitle (other than chapter 2, relating to tax on self-employment income), or prior income, war-profits, or excess-profits tax laws,",
     "but not less than the amount allowable under this subtitle or prior income tax laws. Where no method has been adopted under section 167 (relating to depreciation deduction), the amount allowable shall be determined under the straight line method. Subparagraph (B) of this paragraph shall not apply in respect of any period since February 28, 1913 , and before January 1, 1952 , unless an election has been made under section 1020 (as in effect before the date of the enactment of the Tax Reform Act of 1976). Where for any taxable year before the taxable year 1932 the depletion allowance was based on discovery value or a percentage of income, then the adjustment for depletion for such year shall be based on the depletion which would have been allowable for such year if computed without reference to discovery value or a percentage of income;",
     "in respect of any period—",
     "before March 1, 1913 ,",
     "since February 28, 1913 , during which such property was held by a person or an organization not subject to income taxation under this chapter or prior income tax laws,",
     "since February 28, 1913 , and before January 1, 1958 , during which such property was held by a person subject to tax under part I of subchapter L (or the corresponding provisions of prior income tax laws), to the extent that paragraph (2) does not apply, and",
     "since February 28, 1913 , during which such property was held by a person subject to tax under part II of subchapter L as in effect prior to its repeal by the Tax Reform Act of 1986 (or the corresponding provisions of prior income tax laws), to the extent that paragraph (2) does not apply,",
     "for exhaustion, wear and tear, obsolescence, amortization, and depletion, to the extent sustained;",
     "in the case of stock (to the extent not provided for in the foregoing paragraphs) for the amount of distributions previously made which, under the law applicable to the year in which the distribution was made, either were tax-free or were applicable in reduction of basis (not including distributions made by a corporation which was classified as a personal service corporation under the provisions of the Revenue Act of 1918 ( 40 Stat. 1057 ), or the Revenue Act of 1921 ( 42 Stat. 227 ), out of its earnings or profits which were taxable in accordance with the provisions of section 218 of the Revenue Act of 1918 or 1921);",
     "in the case of any bond (as defined in section 171(d)) the interest on which is wholly exempt from the tax imposed by this subtitle, to the extent of the amortizable bond premium disallowable as a deduction pursuant to section 171(a)(2), and in the case of any other bond (as defined in section 171(d)) to the extent of the deductions allowable pursuant to section 171(a)(1) (or the amount applied to reduce interest payments under section 171(e)(2)) with respect thereto;",
     "in the case of any municipal bond (as defined in section 75(b)), to the extent provided in section 75(a)(2);",
     "in the case of a residence the acquisition of which resulted, under section 1034 (as in effect on the day before the date of the enactment of the Taxpayer Relief Act of 1997), in the nonrecognition of any part of the gain realized on the sale, exchange, or involuntary conversion of another residence, to the extent provided in section 1034(e) (as so in effect);",
     "in the case of property pledged to the Commodity Credit Corporation, to the extent of the amount received as a loan from the Commodity Credit Corporation and treated by the taxpayer as income for the year in which received pursuant to section 77, and to the extent of any deficiency on such loan with respect to which the taxpayer has been relieved from liability;",
     "for amounts allowed as deductions as deferred expenses under section 616(b) (relating to certain expenditures in the development of mines) and resulting in a reduction of the taxpayer’s taxes under this subtitle, but not less than the amounts allowable under such section for the taxable year and prior years;",
     "Repealed. Pub. L. 94–455, title XIX, § 1901(b)(21)(G) , Oct. 4, 1976 , 90 Stat. 1798 ]",
     "for deductions to the extent disallowed under section 268 (relating to sale of land with unharvested crops), notwithstanding the provisions of any other paragraph of this subsection;",
     "Repealed. Pub. L. 113–295, div. A, title II, § 221(a)(75) , Dec. 19, 2014 , 128 Stat. 4049 ]",
     "Repealed. Pub. L. 108–357, title IV, § 413(c)(19) , Oct. 22, 2004 , 118 Stat. 1509 ]",
     "for amounts allowed as deductions under section 174 or 174A(c) and resulting in a reduction of the taxpayers’ taxes under this subtitle, but not less than the amounts allowable under such section for the taxable year and prior years;",
     "for deductions to the extent disallowed under section 272 (relating to disposal of coal or domestic iron ore), notwithstanding the provisions of any other paragraph of this subsection;",
     "in the case of any evidence of indebtedness referred to in section 811(b) (relating to amortization of premium and accrual of discount in the case of life insurance companies), to the extent of the adjustments required under section 811(b) (or the corresponding provisions of prior income tax laws) for the taxable year and all prior taxable years;",
     "to the extent provided in section 1367 in the case of stock of, and indebtedness owed to, shareholders of an S corporation;",
     "to the extent provided in section 961 in the case of stock in controlled foreign corporations (or foreign corporations which were controlled foreign corporations) and of property by reason of which a person is considered as owning such stock;",
     "to the extent provided in section 50(c), in the case of expenditures with respect to which a credit has been allowed under section 38;",
     "for amounts allowed as deductions under section 59(e) (relating to optional 10-year writeoff of certain tax preferences);",
     "to the extent provided in section 1059 (relating to reduction in basis for extraordinary dividends);",
     "in the case of qualified replacement property the acquisition of which resulted under section 1042 in the nonrecognition of any part of the gain realized on the sale or exchange of any property, to the extent provided in section 1042(d), 1 1 So in original. The comma probably should be a semicolon.",
     "in the case of property the acquisition of which resulted under section 1043, 1045, or 1397B in the nonrecognition of any part of the gain realized on the sale of other property, to the extent provided in section 1043(c), 1045(b)(3), or 1397B(b)(4), as the case may be, 1",
     "Repealed. Pub. L. 113–295, div. A, title II, § 221(a)(34)(G) , Dec. 19, 2014 , 128 Stat. 4042 ]",
     "Repealed. Pub. L. 113–295, div. A, title II, § 221(a)(2)(D) , Dec. 19, 2014 , 128 Stat. 4037 ]",
     "to the extent provided in sections 23(g) and 137(e), 1",
     "Repealed. Pub. L. 115–141, div. U, title IV, § 401(d)(4)(B)(iv) , Mar. 23, 2018 , 132 Stat. 1209 ]",
     "in the case of a facility with respect to which a credit was allowed under section 45F, to the extent provided in section 45F(f)(1), 1",
     "in the case of railroad track with respect to which a credit was allowed under section 45G, to the extent provided in section 45G(e)(3), 1",
     "to the extent provided in section 179B(c), 1",
     "to the extent provided in section 179D(e), 1",
     "to the extent provided in section 45L(e), in the case of amounts with respect to which a credit has been allowed under section 45L, 1",
     "to the extent provided in section 25C(g), in the case of amounts with respect to which a credit has been allowed under section 25C, 1",
     "to the extent provided in section 25D(f), in the case of amounts with respect to which a credit has been allowed under section 25D, 1",
     "to the extent provided in section 30B(h)(4), 1",
     "to the extent provided in section 30C(e)(1), 1",
     "to the extent provided in section 30D(f)(1), 1 and",
     "to the extent provided in subsections (b)(2) and (c) of section 1400Z–2.",
     "Whenever it appears that the basis of property in the hands of the taxpayer is a substituted basis, then the adjustments provided in subsection (a) shall be made after first making in respect of such substituted basis proper adjustments of a similar nature in respect of the period during which the property was held by the transferor, donor, or grantor, or during which the other property was held by the person for whom the basis is to be determined. A similar rule shall be applied in the case of a series of substituted bases.",
     "If an additional estate tax is imposed under section 2032A(c)(1) with respect to any interest in property and the qualified heir makes an election under this subsection with respect to the imposition of such tax, the adjusted basis of such interest shall be increased by an amount equal to the excess of—",
     "the fair market value of such interest on the date of the decedent’s death (or the alternate valuation date under section 2032, if the executor of the decedent’s estate elected the application of such section), over",
     "the value of such interest determined under section 2032A(a).",
     "In the case of any partial disposition for which an election under this subsection is made, the increase in basis under paragraph (1) shall be an amount—",
     "which bears the same ratio to the increase which would be determined under paragraph (1) (without regard to this paragraph) with respect to the entire interest, as",
     "the amount of the tax imposed under section 2032A(c)(1) with respect to such disposition bears to the adjusted tax difference attributable to the entire interest (as determined under section 2032A(c)(2)(B)).",
     "For purposes of subparagraph (A), the term “partial disposition” means any disposition or cessation to which subsection (c)(2)(D), (h)(1)(B), or (i)(1)(B) of section 2032A applies.",
     "Any increase in basis under this subsection shall be deemed to have occurred immediately before the disposition or cessation resulting in the imposition of the tax under section 2032A(c)(1).",
     "If the tax under section 2032A(c)(1) is imposed with respect to qualified replacement property (as defined in section 2032A(h)(3)(B)) or qualified exchange property (as defined in section 2032A(i)(3)), the increase in basis under paragraph (1) shall be made by reference to the property involuntarily converted or exchanged (as the case may be).",
     "An election under this subsection shall be made at such time and in such manner as the Secretary shall by regulations prescribe. Such an election, once made, shall be irrevocable.",
     "If an election is made under this subsection with respect to any additional estate tax imposed under section 2032A(c)(1), for purposes of section 6601 (relating to interest on underpayments), the last date prescribed for payment of such tax shall be deemed to be the last date prescribed for payment of the tax imposed by section 2001 with respect to the estate of the decedent (as determined for purposes of section 6601).",
     "If—",
     "the taxpayer acquires any automobile with respect to which a tax was imposed by section 4064, and",
     "the use of such automobile by the taxpayer begins not more than 1 year after the date of the first sale for ultimate use of such automobile,",
     "the basis of such automobile shall be reduced by the amount of the tax imposed by section 4064 with respect to such automobile. In the case of importation, if the date of entry or withdrawal from warehouse for consumption is later than the date of the first sale for ultimate use, such later date shall be substituted for the date of such first sale in the preceding sentence.",
     "For treatment of separate mineral interests as one property, see section 614."]
  -- CA:24916@RTC24916.2000862200
  | .corporation =>
    ["Proper adjustment with regard to the property shall in all cases be made as follows:",
     "(a) For expenditures, receipts, losses, or other items properly chargeable to capital account. However, no adjustment shall be made for any of the following:",
     "(1) Sales or use tax paid or incurred in connection with the acquisition of property for which a tax credit is claimed pursuant to Section 23612.2.",
     "(2) Taxes or other carrying charges described in Section 24426, or for expenditures described in Sections 24364 and 24369 for which deductions have been taken in determining net income for the taxable year or any prior taxable year.",
     "(b) For exhaustion, wear and tear, obsolescence, amortization, and depletion:",
     "(1) In the case of corporations subject to the tax imposed by Chapter 2 (commencing with Section 23101), to the extent sustained prior to January 1, 1928, and to the extent allowed (but not less than the amount allowable) under this part, except that no deduction shall be made for amounts in excess of the amount which would have been allowable had depreciation not been computed on the basis of January 1, 1928, value and amounts in excess of the adjustments required by Section 113(b)(1)(B) of the Federal Revenue Act of 1938 for depletion prior to January 1, 1932.",
     "(2) In the case of a taxpayer subject to the tax imposed by Chapter 3 (commencing with Section 23501), to the extent sustained prior to January 1, 1937, and for periods thereafter to the extent allowed (but not less than the amount allowable) under the provisions of this part.",
     "(3) If a taxpayer has not claimed an amortization deduction for an emergency facility, the adjustment under paragraph (1) shall be made only to the extent ordinarily provided under Sections 24349 and 24372.",
     "(c) In the case of stock (to the extent not provided for in the foregoing subdivisions) for the amount of distributions previously made which, under the law applicable to the year in which the distribution was made, either were tax free or were applicable in reduction of basis (not including distributions made by a corporation, which was classified as a personal service corporation under the provisions of the Federal Revenue Act of 1918 or 1921, out of its earnings or profits which were taxable in accordance with the provisions of Section 218 of the Federal Revenue Act of 1918 or 1921).",
     "(d) (1) In the case of corporations subject to the tax imposed by Chapter 2 (commencing with Section 23101), in the case of any bond, as defined in Section 24363, to the extent of the deductions allowable pursuant to Section 24360 with respect thereto.",
     "(2) In the case of taxpayers subject to the tax imposed by Chapter 3 (commencing with Section 23501), in the case of any bond, as defined in Section 24363, the interest on which is wholly exempt from the tax imposed by this part, to the extent of the amortizable bond premium disallowable as a deduction pursuant to subdivision (b) of Section 24360, and in the case of any other bond, as defined in Section 24363, to the extent of the deductions allowable pursuant to subdivision (a) of Section 24360 (or the amount applied to reduce interest payments under paragraph (2) of subdivision (a) of Section 24363.5) with respect thereto.",
     "(3) In the case of property pledged to the Commodity Credit Corporation, to the extent of the amount received as a loan from the Commodity Credit Corporation and treated by the taxpayer as income for the year in which received pursuant to Section 24273, and to the extent of any deficiency on that loan with respect to which the taxpayer has been relieved from liability.",
     "(e) For amounts allowed as deductions as deferred expenses under Section 616(b) of the Internal Revenue Code, relating to certain expenditures in the development of mines, and resulting in a reduction of the taxpayer’s tax, but not less than the amounts allowable under that section for the taxable year and prior years.",
     "(f) For amounts allowable as deductions as deferred expenses under Section 617(a) of the Internal Revenue Code, relating to certain exploration expenditures, and resulting in a reduction of the taxpayer’s tax, but not less than the amounts allowable under that section for the taxable year and prior years.",
     "(g) For amounts allowed as deductions as deferred expenses under subdivision (a) of Section 24366, relating to research and experimental expenditures, and resulting in a reduction of the corporation’s taxes under this part, but not less than the amounts allowable under that section for the taxable year and prior years.",
     "(h) For amounts allowed as deductions under Sections 24356.2, 24356.3, and 24356.4.",
     "(i) (1) To the extent provided in Section 179A(e)(6)(A) of the Internal Revenue Code, relating to basis reduction for clean-fuel vehicles and certain refueling property.",
     "(2) This subdivision shall apply to property placed in service after June 30, 1993, without regard to taxable year.",
     "(j) In the case of property the acquisition of which resulted under Section 1044 of the Internal Revenue Code, relating to rollover of publicly traded securities gain into specialized small business investment companies, in the nonrecognition of any part of the gain realized on the sale of other property, to the extent provided in Section 1044(d) of the Internal Revenue Code, relating to basis adjustments."]
  -- CA:24917@RTC24917.1997605102
  | .substitution =>
    ["Whenever it appears that the basis of property in the hands of the corporation is a substituted basis, then the adjustments provided in Section 24916 shall be made after first making in respect of that substituted basis proper adjustments of a similar nature in respect of the period during which the property was held by the transferor, donor, or grantor, or during which the other property was held by the person for whom the basis is to be determined. A similar rule shall be applied in the case of a series of substituted bases."]
  -- CA:24914@RTC24914.1955938
  | .donor =>
    ["(a) If the property was acquired by gift after December 31, 1920, the basis shall be the same as it would be in the hands of the donor or the last preceding owner by whom it was not acquired by gift, except that if such basis (adjusted for the period before the date of the gift as provided in Sections 24916 and 24917) is greater than the fair market value of the property at the time of the gift, then for the purpose of determining loss the basis shall be such fair market value. If the facts necessary to determine the basis in the hands of the donor or the last preceding owner are unknown to the donee, the Franchise Tax Board shall, if possible, obtain such facts from such donor or last preceding owner, or any other person cognizant thereof. If the Franchise Tax Board finds it impossible to obtain such facts, the basis in the hands of such donor or last preceding owner shall be the fair market value of such property as found by the Franchise Tax Board as of the date or approximate date at which, according to the best information that the Franchise Tax Board is able to obtain, such property was acquired by such donor or last preceding owner.",
     "(b) If the property was acquired after December 31, 1920, by a transfer in trust (other than by a transfer in trust by a gift, bequest, or devise), the basis shall be the same as it would be in the hands of the grantor increased in the amount of gain or decreased in the amount of loss recognized to the grantor on such transfer under the law applicable to the year in which the transfer was made."]
  -- CA:24915@RTC24915.1961846
  | .giftTax =>
    ["(a) If—",
     "(1) The property is acquired by gift on or after the date of the enactment of this section, the basis shall be the basis determined under Section 24914, increased (but not above the fair market value of the property at the time of the gift) by the amount of federal gift tax paid with respect to such gift, or",
     "(2) The property was acquired by gift before the date of the enactment of this section and has not been sold, exchanged, or otherwise disposed of before such date, the basis of the property shall be increased on such date by the amount of federal gift tax paid with respect to such gift, but such increase shall not exceed an amount equal to the amount by which the fair market value of the property at the time of the gift exceeded the basis of the property in the hands of the donor at the time of the gift.",
     "(b) For purposes of subsection (a), the amount of federal gift tax paid with respect to any gift is an amount which bears the same ratio to the amount of gift tax paid under Chapter 12 of Subtitle B of the Internal Revenue Code of 1954 with respect to all gifts made by the donor for the calendar year in which such gift is made as the amount of such gift bears to the taxable gifts (as defined in Section 2503(a) of the Internal Revenue Code of 1954 but computed without the deduction allowed by Section 2521 of the Internal Revenue Code of 1954) made by the donor during such calendar year. For purposes of the preceding sentence, the amount of any gift shall be the amount included with respect to such gift in determining (for the purposes of Section 2503(a) of the Internal Revenue Code of 1954) the total amount of gifts made during the calendar year, reduced by the amount of any deduction allowed with respect to such gift under Section 2522 of the Internal Revenue Code of 1954 (relating to charitable deduction) or under Section 2523 of the Internal Revenue Code of 1954 (relating to marital deduction).",
     "(c) For purposes of subsection (a), where the donor and his spouse elected, under Section 2513 of the Internal Revenue Code of 1954 to have the gift considered as made one-half by each, the amount of gift tax paid with respect to such gift under Chapter 12 of Subtitle B of the Internal Revenue Code of 1954 shall be the sum of the amounts of tax paid with respect to each half of such gift (computed in the manner provided in subsection (b)).",
     "(d) For purposes of Section 24917, an increase in basis under subsection (a) shall be treated as an adjustment under Section 24916.",
     "(e) With respect to any property acquired by gift before 1955, references in this section to any provision of this part shall be deemed to refer to the corresponding provision of the Federal Internal Revenue Code of 1939 or prior revenue laws which was effective for the year in which such gift was made."]
  -- US:1062@GPO2024
  | .maritime =>
    ["(1) For nonrecognition of gain in connection with the transfer of obsolete vessels to the Maritime Administration under chapter 573 of title 46, United States Code, see section 57307 of title 46.",
     "(2) For recognition of gain or loss in connection with the construction of new vessels, see chapter 533 of title 46, United States Code."]
  -- US:1016@GPO2024
  | .oldDeductions =>
    ["(a) General rule",
     "Proper adjustment in respect of the property shall in all cases be made—",
     "(1) for expenditures, receipts, losses, or other items, properly chargeable to capital account, but no such adjustment shall be made—",
     "(A) for—",
     "(i) taxes or other carrying charges described in section 266; or",
     "(ii) expenditures described in section 173 (relating to circulation expenditures),",
     "for which deductions have been taken by the taxpayer in determining taxable income for the taxable year or prior taxable years; or",
     "(B) for mortality, expense, or other reasonable charges incurred under an annuity or life insurance contract;",
     "(2) in respect of any period since February 28, 1913, for exhaustion, wear and tear, obsolescence, amortization, and depletion, to the extent of the amount—",
     "(A) allowed as deductions in computing taxable income under this subtitle or prior income tax laws, and",
     "(B) resulting (by reason of the deductions so allowed) in a reduction for any taxable year of the taxpayer's taxes under this subtitle (other than chapter 2, relating to tax on self-employment income), or prior income, war-profits, or excess-profits tax laws,",
     "but not less than the amount allowable under this subtitle or prior income tax laws. Where no method has been adopted under section 167 (relating to depreciation deduction), the amount allowable shall be determined under the straight line method. Subparagraph (B) of this paragraph shall not apply in respect of any period since February 28, 1913, and before January 1, 1952, unless an election has been made under section 1020 (as in effect before the date of the enactment of the Tax Reform Act of 1976). Where for any taxable year before the taxable year 1932 the depletion allowance was based on discovery value or a percentage of income, then the adjustment for depletion for such year shall be based on the depletion which would have been allowable for such year if computed without reference to discovery value or a percentage of income;",
     "(3) in respect of any period—",
     "(A) before March 1, 1913,",
     "(B) since February 28, 1913, during which such property was held by a person or an organization not subject to income taxation under this chapter or prior income tax laws,",
     "(C) since February 28, 1913, and before January 1, 1958, during which such property was held by a person subject to tax under part I of subchapter L (or the corresponding provisions of prior income tax laws), to the extent that paragraph (2) does not apply, and",
     "(D) since February 28, 1913, during which such property was held by a person subject to tax under part II of subchapter L as in effect prior to its repeal by the Tax Reform Act of 1986 (or the corresponding provisions of prior income tax laws), to the extent that paragraph (2) does not apply,",
     "for exhaustion, wear and tear, obsolescence, amortization, and depletion, to the extent sustained;",
     "(4) in the case of stock (to the extent not provided for in the foregoing paragraphs) for the amount of distributions previously made which, under the law applicable to the year in which the distribution was made, either were tax-free or were applicable in reduction of basis (not including distributions made by a corporation which was classified as a personal service corporation under the provisions of the Revenue Act of 1918 (40 Stat. 1057), or the Revenue Act of 1921 (42 Stat. 227), out of its earnings or profits which were taxable in accordance with the provisions of section 218 of the Revenue Act of 1918 or 1921);",
     "(5) in the case of any bond (as defined in section 171(d)) the interest on which is wholly exempt from the tax imposed by this subtitle, to the extent of the amortizable bond premium disallowable as a deduction pursuant to section 171(a)(2), and in the case of any other bond (as defined in section 171(d)) to the extent of the deductions allowable pursuant to section 171(a)(1) (or the amount applied to reduce interest payments under section 171(e)(2)) with respect thereto;",
     "(6) in the case of any municipal bond (as defined in section 75(b)), to the extent provided in section 75(a)(2);",
     "(7) in the case of a residence the acquisition of which resulted, under section 1034 (as in effect on the day before the date of the enactment of the Taxpayer Relief Act of 1997), in the nonrecognition of any part of the gain realized on the sale, exchange, or involuntary conversion of another residence, to the extent provided in section 1034(e) (as so in effect);",
     "(8) in the case of property pledged to the Commodity Credit Corporation, to the extent of the amount received as a loan from the Commodity Credit Corporation and treated by the taxpayer as income for the year in which received pursuant to section 77, and to the extent of any deficiency on such loan with respect to which the taxpayer has been relieved from liability;",
     "(9) for amounts allowed as deductions as deferred expenses under section 616(b) (relating to certain expenditures in the development of mines) and resulting in a reduction of the taxpayer's taxes under this subtitle, but not less than the amounts allowable under such section for the taxable year and prior years;",
     "[(10) Repealed. Pub. L. 94–455, title XIX, §1901(b)(21)(G), Oct. 4, 1976, 90 Stat. 1798]",
     "(11) for deductions to the extent disallowed under section 268 (relating to sale of land with unharvested crops), notwithstanding the provisions of any other paragraph of this subsection;",
     "[(12) Repealed. Pub. L. 113–295, div. A, title II, §221(a)(75), Dec. 19, 2014, 128 Stat. 4049]",
     "[(13) Repealed. Pub. L. 108–357, title IV, §413(c)(19), Oct. 22, 2004, 118 Stat. 1509]",
     "(14) for amounts allowed as deductions as deferred expenses under section 174(b)(1) 1 (relating to research and experimental expenditures) and resulting in a reduction of the taxpayers' taxes under this subtitle, but not less than the amounts allowable under such section for the taxable year and prior years;",
     "(15) for deductions to the extent disallowed under section 272 (relating to disposal of coal or domestic iron ore), notwithstanding the provisions of any other paragraph of this subsection;",
     "(16) in the case of any evidence of indebtedness referred to in section 811(b) (relating to amortization of premium and accrual of discount in the case of life insurance companies), to the extent of the adjustments required under section 811(b) (or the corresponding provisions of prior income tax laws) for the taxable year and all prior taxable years;",
     "(17) to the extent provided in section 1367 in the case of stock of, and indebtedness owed to, shareholders of an S corporation;",
     "(18) to the extent provided in section 961 in the case of stock in controlled foreign corporations (or foreign corporations which were controlled foreign corporations) and of property by reason of which a person is considered as owning such stock;",
     "(19) to the extent provided in section 50(c), in the case of expenditures with respect to which a credit has been allowed under section 38;",
     "(20) for amounts allowed as deductions under section 59(e) (relating to optional 10-year writeoff of certain tax preferences);",
     "(21) to the extent provided in section 1059 (relating to reduction in basis for extraordinary dividends);",
     "(22) in the case of qualified replacement property the acquisition of which resulted under section 1042 in the nonrecognition of any part of the gain realized on the sale or exchange of any property, to the extent provided in section 1042(d),2",
     "(23) in the case of property the acquisition of which resulted under section 1043, 1045, or 1397B in the nonrecognition of any part of the gain realized on the sale of other property, to the extent provided in section 1043(c), 1045(b)(3), or 1397B(b)(4), as the case may be,2",
     "[(24) Repealed. Pub. L. 113–295, div. A, title II, §221(a)(34)(G), Dec. 19, 2014, 128 Stat. 4042]",
     "[(25) Repealed. Pub. L. 113–295, div. A, title II, §221(a)(2)(D), Dec. 19, 2014, 128 Stat. 4037]",
     "(26) to the extent provided in sections 23(g) and 137(e),2",
     "[(27) Repealed. Pub. L. 115–141, div. U, title IV, §401(d)(4)(B)(iv), Mar. 23, 2018, 132 Stat. 1209]",
     "(28) in the case of a facility with respect to which a credit was allowed under section 45F, to the extent provided in section 45F(f)(1),2",
     "(29) in the case of railroad track with respect to which a credit was allowed under section 45G, to the extent provided in section 45G(e)(3),2",
     "(30) to the extent provided in section 179B(c),2",
     "(31) to the extent provided in section 179D(e),2",
     "(32) to the extent provided in section 45L(e), in the case of amounts with respect to which a credit has been allowed under section 45L,2",
     "(33) to the extent provided in section 25C(g), in the case of amounts with respect to which a credit has been allowed under section 25C,2",
     "(34) to the extent provided in section 25D(f), in the case of amounts with respect to which a credit has been allowed under section 25D,2",
     "(35) to the extent provided in section 30B(h)(4),2",
     "(36) to the extent provided in section 30C(e)(1),2",
     "(37) to the extent provided in section 30D(f)(1),2 and",
     "(38) to the extent provided in subsections (b)(2) and (c) of section 1400Z–2.",
     "(b) Substituted basis",
     "Whenever it appears that the basis of property in the hands of the taxpayer is a substituted basis, then the adjustments provided in subsection (a) shall be made after first making in respect of such substituted basis proper adjustments of a similar nature in respect of the period during which the property was held by the transferor, donor, or grantor, or during which the other property was held by the person for whom the basis is to be determined. A similar rule shall be applied in the case of a series of substituted bases.",
     "(c) Increase in basis of property on which additional estate tax is imposed",
     "(1) Tax imposed with respect to entire interest",
     "If an additional estate tax is imposed under section 2032A(c)(1) with respect to any interest in property and the qualified heir makes an election under this subsection with respect to the imposition of such tax, the adjusted basis of such interest shall be increased by an amount equal to the excess of—",
     "(A) the fair market value of such interest on the date of the decedent's death (or the alternate valuation date under section 2032, if the executor of the decedent's estate elected the application of such section), over",
     "(B) the value of such interest determined under section 2032A(a).",
     "(2) Partial dispositions",
     "(A) In general",
     "In the case of any partial disposition for which an election under this subsection is made, the increase in basis under paragraph (1) shall be an amount—",
     "(i) which bears the same ratio to the increase which would be determined under paragraph (1) (without regard to this paragraph) with respect to the entire interest, as",
     "(ii) the amount of the tax imposed under section 2032A(c)(1) with respect to such disposition bears to the adjusted tax difference attributable to the entire interest (as determined under section 2032A(c)(2)(B)).",
     "(B) Partial disposition",
     "For purposes of subparagraph (A), the term \"partial disposition\" means any disposition or cessation to which subsection (c)(2)(D), (h)(1)(B), or (i)(1)(B) of section 2032A applies.",
     "(3) Time adjustment made",
     "Any increase in basis under this subsection shall be deemed to have occurred immediately before the disposition or cessation resulting in the imposition of the tax under section 2032A(c)(1).",
     "(4) Special rule in the case of substituted property",
     "If the tax under section 2032A(c)(1) is imposed with respect to qualified replacement property (as defined in section 2032A(h)(3)(B)) or qualified exchange property (as defined in section 2032A(i)(3)), the increase in basis under paragraph (1) shall be made by reference to the property involuntarily converted or exchanged (as the case may be).",
     "(5) Election",
     "(A) In general",
     "An election under this subsection shall be made at such time and in such manner as the Secretary shall by regulations prescribe. Such an election, once made, shall be irrevocable.",
     "(B) Interest on recaptured amount",
     "If an election is made under this subsection with respect to any additional estate tax imposed under section 2032A(c)(1), for purposes of section 6601 (relating to interest on underpayments), the last date prescribed for payment of such tax shall be deemed to be the last date prescribed for payment of the tax imposed by section 2001 with respect to the estate of the decedent (as determined for purposes of section 6601).",
     "(d) Reduction in basis of automobile on which gas guzzler tax was imposed",
     "If—",
     "(1) the taxpayer acquires any automobile with respect to which a tax was imposed by section 4064, and",
     "(2) the use of such automobile by the taxpayer begins not more than 1 year after the date of the first sale for ultimate use of such automobile,",
     "the basis of such automobile shall be reduced by the amount of the tax imposed by section 4064 with respect to such automobile. In the case of importation, if the date of entry or withdrawal from warehouse for consumption is later than the date of the first sale for ultimate use, such later date shall be substituted for the date of such first sale in the preceding sentence.",
     "(e) Cross reference",
     "For treatment of separate mineral interests as one property, see section 614."]
end TaxLaw.ReplacementLaw
