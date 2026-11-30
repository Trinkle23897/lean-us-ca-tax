import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.BusinessCreditsWineCharacteristicsLaw
open Lean

inductive Code where
  | naturalCellar
  | grapeLimits
  | berryLimits
  | extraSweet
  | specialFormula
  | farmWine
  | geographicName
  | wineTerminology
  | spiritsOffenses
  | documentOffenses
  | containerOffenses
  | denaturedOffenses
  | drawbackOffenses
  | seizedGoods
  | taxpaidRemaining
  | improperPackage
  | propertyForfeiture
  | wineOffenses
  | beerOffenses
  | signOffenses
  | spiritsArrears
  | liquorAggravation
  | liquorProperty
  | liquorDisposal
  | tobaccoRates
  | tobaccoScope
  | tobaccoCollection
  | tobaccoRelease
  | tobaccoLoss
  | tobaccoBond
  | tobaccoApplicant
  | tobaccoPermit
  | tobaccoLabels
  | tobaccoSiteTax
  | tobaccoSpecialPayment
  | tobaccoSpecialPlaces
  | removedTobacco
  | exportTobacco
  | tobaccoAssessment
  | tobaccoProceeding
  | seizedTobacco
  | chapter53Occupation
  | chapter53TransferTax
  | chapter53Approval
  | chapter53MakingTax
  | chapter53Registry
  | chapter53Identity
  | chapter53Import
  | chapter53Scope
  | chapter53Evidence
  | chapter53BusinessExemption
  | chapter53EventExemption
  | chapter53LocalAgency
  | chapter53Violation
  | chapter53Forfeiture
  | preparedPosition
  | preparerFailure
  | preparerLimit
  | promotionClaim
  | aidedReturn
  | unfoundedReturn
  | promoterSuit
  | preparerDisclosure
  | assessmentConsent
  | errantAppraisal
  | energyCertification
  | stampCharge
  | insolventPenalty
  | invalidChildElection
  | assessableCivil
  | civilCourtCharge
  | incorrectRefund
  | foreignTrustPenalty
  | foreignExchangeFailure
  | unsupportedCertificate
  | foundationRepeat
  | foreignCreditChange
  | taxFavoredReports
  | planRecordCharge
  | brokerStatementCharge
  | oidReportingCharge
  | politicalRequestCharge
  | governmentServiceOffer
  | undisclosedTreaty
  | contributionNoticePenalty
  | donatedVehicleStatement
  | assistanceNoticeFailure
  | incorrectAgencyReturn
  | incorrectStatement
  | statementCategories
  | dyedTaxCharge
  | inspectionRefusal
  | displayFailures
  | registrationDays
  | facilityReporting
  | systemPenalty
  | fuelCompliance
  | unfiledDeclarations
  | zonePenalty
  | zoneFundReturn
  | zoneBusinessStatement
  | returnAdditions
  | requiredDeposits
  | responsibleCharge
  | underpaymentClock
  | overpaymentClock
  | interestReferences
  | quarterlyRates
  | dailyCompounding
  | cashTaxReserve
  | yearsToAssess
  | levyAfterAssessment
  | collectionTolling
  | assessmentCrossSections
  | refundLimitUS
  | adjudicatedRefund
  | deemedReceipt
  | refundReferences
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .naturalCellar => "US:5382"
  | .grapeLimits => "US:5383"
  | .berryLimits => "US:5384"
  | .extraSweet => "US:5385"
  | .specialFormula => "US:5386"
  | .farmWine => "US:5387"
  | .geographicName => "US:5388"
  | .wineTerminology => "US:5392"
  | .spiritsOffenses => "US:5601"
  | .documentOffenses => "US:5603"
  | .containerOffenses => "US:5604"
  | .denaturedOffenses => "US:5607"
  | .drawbackOffenses => "US:5608"
  | .seizedGoods => "US:5609"
  | .taxpaidRemaining => "US:5612"
  | .improperPackage => "US:5613"
  | .propertyForfeiture => "US:5615"
  | .wineOffenses => "US:5661"
  | .beerOffenses => "US:5674"
  | .signOffenses => "US:5681"
  | .spiritsArrears => "US:5684"
  | .liquorAggravation => "US:5685"
  | .liquorProperty => "US:5686"
  | .liquorDisposal => "US:5688"
  | .tobaccoRates => "US:5701"
  | .tobaccoScope => "US:5702"
  | .tobaccoCollection => "US:5703"
  | .tobaccoRelease => "US:5704"
  | .tobaccoLoss => "US:5705"
  | .tobaccoBond => "US:5711"
  | .tobaccoApplicant => "US:5712"
  | .tobaccoPermit => "US:5713"
  | .tobaccoLabels => "US:5723"
  | .tobaccoSiteTax => "US:5731"
  | .tobaccoSpecialPayment => "US:5732"
  | .tobaccoSpecialPlaces => "US:5733"
  | .removedTobacco => "US:5751"
  | .exportTobacco => "US:5754"
  | .tobaccoAssessment => "US:5761"
  | .tobaccoProceeding => "US:5762"
  | .seizedTobacco => "US:5763"
  | .chapter53Occupation => "US:5801"
  | .chapter53TransferTax => "US:5811"
  | .chapter53Approval => "US:5812"
  | .chapter53MakingTax => "US:5821"
  | .chapter53Registry => "US:5841"
  | .chapter53Identity => "US:5842"
  | .chapter53Import => "US:5844"
  | .chapter53Scope => "US:5845"
  | .chapter53Evidence => "US:5848"
  | .chapter53BusinessExemption => "US:5851"
  | .chapter53EventExemption => "US:5852"
  | .chapter53LocalAgency => "US:5853"
  | .chapter53Violation => "US:5861"
  | .chapter53Forfeiture => "US:5872"
  | .preparedPosition => "US:6694"
  | .preparerFailure => "US:6695"
  | .preparerLimit => "US:6696"
  | .promotionClaim => "US:6700"
  | .aidedReturn => "US:6701"
  | .unfoundedReturn => "US:6702"
  | .promoterSuit => "US:6703"
  | .preparerDisclosure => "US:6713"
  | .assessmentConsent => "US:6751"
  | .errantAppraisal => "US:6695A"
  | .energyCertification => "US:6695B"
  | .stampCharge => "US:6653"
  | .insolventPenalty => "US:6658"
  | .invalidChildElection => "US:6659"
  | .assessableCivil => "US:6671"
  | .civilCourtCharge => "US:6673"
  | .incorrectRefund => "US:6676"
  | .foreignTrustPenalty => "US:6677"
  | .foreignExchangeFailure => "US:6679"
  | .unsupportedCertificate => "US:6682"
  | .foundationRepeat => "US:6684"
  | .foreignCreditChange => "US:6689"
  | .taxFavoredReports => "US:6693"
  | .planRecordCharge => "US:6704"
  | .brokerStatementCharge => "US:6705"
  | .oidReportingCharge => "US:6706"
  | .politicalRequestCharge => "US:6710"
  | .governmentServiceOffer => "US:6711"
  | .undisclosedTreaty => "US:6712"
  | .contributionNoticePenalty => "US:6714"
  | .donatedVehicleStatement => "US:6720"
  | .assistanceNoticeFailure => "US:6720C"
  | .incorrectAgencyReturn => "US:6721"
  | .incorrectStatement => "US:6722"
  | .statementCategories => "US:6724"
  | .dyedTaxCharge => "US:6715"
  | .inspectionRefusal => "US:6717"
  | .displayFailures => "US:6718"
  | .registrationDays => "US:6719"
  | .facilityReporting => "US:6725"
  | .systemPenalty => "US:6715A"
  | .fuelCompliance => "US:6720A"
  | .unfiledDeclarations => "US:6652"
  | .zonePenalty => "US:6726"
  | .zoneFundReturn => "US:6039K"
  | .zoneBusinessStatement => "US:6039L"
  | .returnAdditions => "US:6651"
  | .requiredDeposits => "US:6656"
  | .responsibleCharge => "US:6672"
  | .underpaymentClock => "US:6601"
  | .overpaymentClock => "US:6611"
  | .interestReferences => "US:6612"
  | .quarterlyRates => "US:6621"
  | .dailyCompounding => "US:6622"
  | .cashTaxReserve => "US:6603"
  | .yearsToAssess => "US:6501"
  | .levyAfterAssessment => "US:6502"
  | .collectionTolling => "US:6503"
  | .assessmentCrossSections => "US:6504"
  | .refundLimitUS => "US:6511"
  | .adjudicatedRefund => "US:6512"
  | .deemedReceipt => "US:6513"
  | .refundReferences => "US:6515"

def Code.words : Code → List String
  -- US:5382
  | .naturalCellar =>
    ["Proper cellar treatment of natural wine constitutes—",
    "subject to paragraph (2), those practices and procedures in the United States, whether historical or newly developed, of using various methods and materials to correct or stabilize the wine, or the fruit juice from which it is made, so as to produce a finished product acceptable in good commercial practice in accordance with regulations prescribed by the Secretary; and",
    "subject to paragraph (3), in the case of wine produced and imported subject to an international agreement or treaty, those practices and procedures acceptable to the United States under such agreement or treaty.",
    "For purposes of paragraph (1)(A), where a particular treatment has been used in customary commercial practice in the United States, it shall continue to be recognized as a proper cellar treatment in the absence of regulations prescribed by the Secretary finding such treatment not to be proper cellar treatment within the meaning of this subsection.",
    "In the case of imported wine produced after December 31, 2004 , the Secretary shall accept the practices and procedures used to produce such wine, if, at the time of importation—",
    "the Secretary has on file or is provided with a certification from the government of the producing country, accompanied by an affirmed laboratory analysis, that the practices and procedures used to produce the wine constitute proper cellar treatment under paragraph (1)(A),",
    "the Secretary has on file or is provided with such certification, if any, as may be required by an international agreement or treaty under paragraph (1)(B), or",
    "in the case of an importer that owns or controls or that has an affiliate that owns or controls a winery operating under a basic permit issued by the Secretary, the importer certifies that the practices and procedures used to produce the wine constitute proper cellar treatment under paragraph (1)(A).",
    "For purposes of this paragraph, the term “affiliate” has the meaning given such term by section 117(a)(4) of the Federal Alcohol Administration Act ( 27 U.S.C. 211(a)(4) ) and includes a winery’s parent or subsidiary or any other entity in which the winery’s parent or subsidiary has an ownership interest.",
    "The practices and procedures specifically enumerated in this subsection shall be deemed proper cellar treatment for natural wine:",
    "The preparation and use of pure concentrated or unconcentrated juice or must. Concentrated juice or must reduced with water to its original density or to not less than 22 degrees Brix or unconcentrated juice or must reduced with water to not less than 22 degrees Brix shall be deemed to be juice or must, and shall include such amounts of water to clear crushing equipment as regulations prescribed by the Secretary may provide.",
    "The addition to natural wine, or to concentrated or unconcentrated juice or must, from one kind of fruit, of wine spirits (whether or not tax-paid) distilled in the United States from the same kind of fruit; except that (A) the wine, juice, or concentrate shall not have an alcoholic content in excess of 24 percent by volume after the addition of wine spirits, and (B) in the case of still wines, wine spirits may be added in any State only to natural wines produced by fermentation in bonded wine cellars located within the same State.",
    "Amelioration and sweetening of natural grape wines in accordance with section 5383.",
    "Amelioration and sweetening of natural wines from fruits other than grapes in accordance with section 5384.",
    "In the case of effervescent wines, such preparations for refermentation and for dosage as may be acceptable in good commercial practice, but only if the alcoholic content of the finished product does not exceed 14 percent by volume.",
    "The natural darkening of the sugars or other elements in juice, must, or wine due to storage, concentration, heating processes, or natural oxidation.",
    "The blending of natural wines with each other or with heavy-bodied blending wine or with concentrated or unconcentrated juice, whether or not such juice contains wine spirits, if the wines, juice, or wine spirits are from the same kind of fruit.",
    "Such use of acids to correct natural deficiencies and stabilize the wine as may be acceptable in good commercial practice.",
    "The addition—",
    "to natural grape or berry wine of the winemaker’s own production, of volatile fruit-flavor concentrate produced from the same kind and variety of grape or berry at a plant qualified under section 5511, or",
    "to natural fruit wine (other than grape or berry) of the winemaker’s own production, of volatile fruit-flavor concentrate produced from the same kind of fruit at such a plant,",
    "so long as the proportion of the volatile fruit-flavor concentrate to the wine does not exceed the proportion of the volatile fruit-flavor concentrate to the original juice or must from which it was produced. The transfer of volatile fruit-flavor concentrate from a plant qualified under section 5511 to a bonded wine cellar and its storage and use in such a cellar shall be under such applications and bonds, and under such other requirements, as may be provided in regulations prescribed by the Secretary.",
    "The Secretary may by regulations prescribe limitations on the preparation and use of clarifying, stabilizing, preserving, fermenting, and corrective methods or materials, to the extent that such preparation or use is not acceptable in good commercial practice.",
    "For purposes of this part, juice, concentrated juice, or must processed at a plant qualified under section 5511 may be deemed to be pure juice, concentrated juice, or must even though volatile fruit flavor has been removed if, at a plant qualified under section 5511 or at the bonded wine cellar, there is added to such juice, concentrated juice, or must, or (in the case of a bonded wine cellar) to wine of the winemaker’s own production made therefrom, either the identical volatile flavor removed or—",
    "in the case of natural grape or berry wine of the winemaker’s own production, an equivalent quantity of volatile fruit-flavor concentrate produced at such a plant and derived from the same kind and variety of grape or berry, or",
    "in the case of natural fruit wine (other than grape or berry wine) of the winemaker’s own production, an equivalent quantity of volatile fruit-flavor concentrate produced at such a plant and derived from the same kind of fruit."]
  -- US:5383
  | .grapeLimits =>
    ["Any natural grape wine may be sweetened after fermentation and before taxpayment with pure dry sugar or liquid sugar if the total solids content of the finished wine does not exceed 12 percent of the weight of the wine and the alcoholic content of the finished wine after sweetening is not more than 14 percent by volume; except that the use under this subsection of liquid sugar shall be limited so that the resultant volume will not exceed the volume which could result from the maximum authorized use of pure dry sugar only.",
    "Before, during, and after fermentation, ameliorating materials consisting of pure dry sugar or liquid sugar, water, or a combination of sugar and water, may be added to natural grape wines of a winemaker’s own production when such wines are made from juice having a natural fixed acid content of more than five parts per thousand (calculated before fermentation and as tartaric acid). Ameliorating material so added shall not reduce the natural fixed acid content of the juice to less than five parts per thousand, nor exceed 35 percent of the volume of juice (calculated exclusive of pulp) and ameliorating material combined.",
    "Any wine produced under this subsection may be sweetened by the producer thereof, after amelioration and fermentation, with pure dry sugar or liquid sugar if the total solids content of the finished wine does not exceed (A) 17 percent by weight if the alcoholic content is more than 14 percent by volume, or (B) 21 percent by weight if the alcoholic content is not more than 14 percent by volume. The use under this paragraph of liquid sugar shall be limited to cases where the resultant volume does not exceed the volume which could result from the maximum authorized use of pure dry sugar only.",
    "Wine spirits may be added (whether or not wine spirits were previously added) to wine produced under this subsection only if the wine contains not more than 14 percent of alcohol by volume derived from fermentation."]
  -- US:5384
  | .berryLimits =>
    ["To natural wine made from berries or fruit other than grapes, pure dry sugar or liquid sugar may be added to the juice in the fermenter, or to the wine after fermentation; but only if such wine has not more than 14 percent alcohol by volume after complete fermentation, or after complete fermentation and sweetening, and a total solids content not in excess of 21 percent by weight; and except that the use under this subsection of liquid sugar shall be limited so that the resultant volume will not exceed the volume which could result from the maximum authorized use of pure dry sugar only.",
    "Any natural fruit or berry wine (other than grape wine) of a winemaker’s own production may, if not made under subsection (a) of this section, be ameliorated to correct high acid content. Ameliorating material calculations and accounting shall be separate for wines made from each different kind of fruit.",
    "Pure dry sugar or liquid sugar may be used in the production of wines under this subsection for the purpose of correcting natural deficiencies, but not to such an extent as would reduce the natural fixed acid in the corrected juice or wine to five parts per thousand. The quantity of sugar so used shall not exceed the quantity which would have been required to adjust the juice, prior to fermentation, to a total solids content of 25 degrees (Brix). Such sugar shall be added prior to the completion of fermentation of the wine. After such addition of the sugar, the wine or juice shall be treated and accounted for as provided in section 5383(b), covering the production of high acid grape wines, except that—",
    "Natural fixed acid shall be calculated as malic acid for apple wine and as citric acid for other fruit and berry wines, instead of tartaric acid;",
    "Juice adjusted with pure dry sugar or liquid sugar as provided in this paragraph shall be treated in the same manner as original natural juice under the provisions of section 5383(b); except that if liquid sugar is used, the volume of water contained therein must be deducted from the volume of ameliorating material authorized;",
    "Wines made under this subsection shall have a total solids content of not more than 21 percent by weight, whether or not wine spirits have been added; and",
    "Wines made exclusively from any fruit or berry with a natural fixed acid of 20 parts per thousand or more (before any correction of such fruit or berry) shall be entitled to a volume of ameliorating material not in excess of 60 percent (in lieu of 35 percent)."]
  -- US:5385
  | .extraSweet =>
    ["Specially sweetened natural wine is the product made by adding to natural wine of the winemaker’s own production a sufficient quantity of pure dry sugar, or juice or concentrated juice from the same kind of fruit, separately or in combination, to produce a finished product having a total solids content in excess of 17 percent by weight and an alcoholic content of not more than 14 percent by volume, and shall include extra sweet kosher wine and similarly heavily sweetened wines.",
    "Specially sweetened natural wines may be blended with each other, or with natural wine or heavy bodied blending wine in the further production of specially sweetened natural wine only, if the wines so blended are made from the same kind of fruit. Wines produced under this section may be cellar treated under the provisions of section 5382(a) and (c). Wine spirits may not be added to specially sweetened natural wine."]
  -- US:5386
  | .specialFormula =>
    ["Special natural wines are the products made, pursuant to a formula approved under this section, from a base of natural wine (including heavy-bodied blending wine) exclusively, with the addition, before, during or after fermentation, of natural herbs, spices, fruit juices, aromatics, essences, and other natural flavorings in such quantities or proportions as to enable such products to be distinguished from any natural wine not so treated, and with or without carbon dioxide naturally or artificially added, and with or without the addition, separately or in combination, of pure dry sugar or a solution of pure dry sugar and water, or caramel. No added wine spirits or alcohol or other spirits shall be used in any wine under this section except as may be contained in the natural wine (including heavy-bodied blending wine) used as a base or except as may be necessary in the production of approved essences or similar approved flavorings. The Brix degree of any solution of pure dry sugar and water used may be limited by regulations prescribed by the Secretary in accordance with good commercial practice.",
    "Special natural wines may be cellar treated under the provisions of section 5382(a) and (c)."]
  -- US:5387
  | .farmWine =>
    ["Wines made from agricultural products other than the juice of fruit shall be made in accordance with good commercial practice as may be prescribed by the Secretary by regulations. Wines made in accordance with such regulations shall be classed as “standard agricultural wines”. Wines made under this section may be cellar treated under the provisions of section 5382(a) and (c).",
    "No wine spirits may be added to wines produced under this section, nor shall any coloring material or herbs or other flavoring material (except hops in the case of honey wine) be used in their production.",
    "Wines from different agricultural commodities shall not be blended together."]
  -- US:5388
  | .geographicName =>
    ["Standard wines may be removed from premises subject to the provisions of this subchapter and be marked, transported, and sold under their proper designation as to kind and origin, or, if there is no such designation known to the trade or consumers, then under a truthful and adequate statement of composition.",
    "Wines other than standard wines may be removed for consumption or sale and be marked, transported, or sold only under such designation as to kind and origin as adequately describes the true composition of such products and as adequately distinguish them from standard wines, as regulations prescribed by the Secretary shall provide.",
    "Semi-generic designations may be used to designate wines of an origin other than that indicated by such name only if—",
    "there appears in direct conjunction therewith an appropriate appellation of origin disclosing the true place of origin of the wine, and",
    "the wine so designated conforms to the standard of identity, if any, for such wine contained in the regulations under this section or, if there is no such standard, to the trade understanding of such class or type.",
    "Except as provided in subparagraph (B), a name of geographic significance, which is also the designation of a class or type of wine, shall be deemed to have become semi-generic only if so found by the Secretary.",
    "The following names shall be treated as semi-generic: Angelica, Burgundy, Claret, Chablis, Champagne, Chianti, Malaga, Marsala, Madeira, Moselle, Port, Rhine Wine or Hock, Sauterne, Haut Sauterne, Sherry, Tokay.",
    "In the case of any wine to which this paragraph applies—",
    "paragraph (1) shall not apply,",
    "in the case of wine of the European Community, designations referred to in subparagraph (C)(i) may be used for such wine only if the requirement of subparagraph (B)(ii) is met, and",
    "in the case any other wine bearing a brand name, or brand name and fanciful name, semi-generic designations may be used for such wine only if the requirements of clauses (i), (ii), and (iii) of subparagraph (B) are met.",
    "The requirement of this clause is met if there appears in direct conjunction with the semi-generic designation an appropriate appellation of origin disclosing the origin of the wine.",
    "The requirement of this clause is met if the wine conforms to the standard of identity, if any, for such wine contained in the regulations under this section or, if there is no such standard, to the trade understanding of such class or type.",
    "The requirement of this clause is met if the person, or its successor in interest, using the semi-generic designation held a Certificate of Label Approval or Certificate of Exemption from Label Approval issued by the Secretary for a wine label bearing such brand name, or brand name and fanciful name, before March 10, 2006 , on which such semi-generic designation appeared.",
    "Except as provided in clause (ii), this paragraph shall apply to any grape wine which is designated as Burgundy, Claret, Chablis, Champagne, Chianti, Malaga, Marsala, Madeira, Moselle, Port, Retsina, Rhine Wine or Hock, Sauterne, Haut Sauterne, Sherry, or Tokay.",
    "This paragraph shall not apply to wine which—",
    "contains less than 7 percent or more than 24 percent alcohol by volume,",
    "is intended for sale outside the United States, or",
    "does not bear a brand name."]
  -- US:5392
  | .wineTerminology =>
    ["For purposes of this subchapter the term “standard wine” means natural wine, specially sweetened natural wine, special natural wine, and standard agricultural wine, produced in accordance with the provisions of sections 5381, 5385, 5386, and 5387, respectively.",
    "For purposes of this subchapter the term “heavy bodied blending wine” means wine made from fruit without added sugar, and with or without added wine spirits, and conforming to the definition of natural wine in all respects except as to maximum total solids content.",
    "For purposes of this subchapter the term “pure sugar” means pure refined sugar, suitable for human consumption, having a dextrose equivalent of not less than 95 percent on a dry basis, and produced from cane, beets, or fruit, or from grain or other sources of starch. Invert sugar syrup produced from such pure sugar by recognized methods of inversion may be used to prepare any sugar syrup, or solution of water and pure sugar, authorized in this subchapter.",
    "For purposes of this subchapter the term “total solids”, in the case of wine, means the degrees Brix of the dealcoholized wine.",
    "For purposes of this subchapter the term “same kind of fruit” includes, in the case of grapes, all of the several species and varieties of grapes. In the case of fruits other than grapes, this term includes all of the several species and varieties of any given kind; except that this shall not preclude a more precise identification of the composition of the product for the purpose of its designation.",
    "For purposes of this subchapter the term “own production”, when used with reference to wine in a bonded wine cellar, means wine produced by fermentation in the same bonded wine cellar, whether or not produced by a predecessor in interest at such bonded wine cellar. This term may also include, under regulations, wine produced by fermentation in bonded wine cellars owned or controlled by the same or affiliated persons or firms when located within the same State; the term “affiliated” shall be deemed to include any one or more bonded wine cellar proprietors associated as members of any farm cooperative, or any one or more bonded wine cellar proprietors affiliated within the meaning of section 117(a)(5) of the Federal Alcohol Administration Act, as amended ( 27 U.S.C. 211 ).",
    "For purposes of this subchapter the term “liquid sugar” means a substantially colorless pure sugar and water solution containing not less than 60 percent pure sugar by weight (60 degrees Brix.)"]
  -- US:5601
  | .spiritsOffenses =>
    ["Any person who—",
    "has in his possession or custody, or under his control, any still or distilling apparatus set up which is not registered, as required by section 5179(a); or",
    "engages in the business of a distiller or processor without having filed application for and received notice of registration, as required by section 5171(c); or",
    "engages, or intends to engage, in the business of distiller, warehouseman, or processor of distilled spirits, and files a false or fraudulent application under section 5171; or",
    "carries on the business of a distiller, warehouseman, or processor without having given bond as required by law; or",
    "engages, or intends to engage, in the business of distiller, warehouseman, or processor of distilled spirits, and gives any false, forged, or fraudulent bond, under subchapter B; or",
    "uses, or possesses with intent to use, any still, boiler, or other utensil for the purpose of producing distilled spirits, or aids or assists therein, or causes or procures the same to be done, in any dwelling house, or in any shed, yard, or inclosure connected with such dwelling house (except as authorized under section 5178(a)(1)(C)), or on board any vessel or boat, or on any premises where beer or wine is made or produced, or where liquors of any description are retailed, or on premises where any other business is carried on (except when authorized under section 5178(b)); or",
    "except as otherwise provided in this chapter, makes or ferments mash, wort, or wash, fit for distillation or for the production of distilled spirits, in any building or on any premises other than the designated premises of a distilled spirits plant lawfully qualified to produce distilled spirits, or removes, without authorization by the Secretary, any mash, wort, or wash, so made or fermented, from the designated premises of such lawfully qualified plant before being distilled; or",
    "not being a distiller authorized by law to produce distilled spirits, produces distilled spirits by distillation or any other process from any mash, wort, wash, or other material; or",
    "except as otherwise provided in this chapter, uses distilled spirits in any process of manufacture unless such spirits—",
    "have been produced in the United States by a distiller authorized by law to produce distilled spirits and withdrawn in compliance with law; or",
    "have been imported (or otherwise brought into the United States) and withdrawn in compliance with law; or",
    "engages in or carries on the business of a processor—",
    "with intent to defraud the United States of any tax on the distilled spirits processed by him; or",
    "with intent to aid, abet, or assist any person or persons in defrauding the United States of the tax on any distilled spirits; or",
    "purchases, receives, or processes any distilled spirits, knowing or having reasonable grounds to believe that any tax due on such spirits has not been paid or determined as required by law; or",
    "removes, other than as authorized by law, any distilled spirits on which the tax has not been paid or determined, from the place of manufacture or storage, or from any instrument of transportation, or conceals spirits so removed; or",
    "adds, or causes to be added, any ingredient or substance (other than ingredients or substances authorized by law to be added) to any distilled spirits before the tax is paid thereon, or determined as provided by law, for the purpose of creating fictitious proof; or",
    "after the time fixed in the notice given under section 5221(a) to suspend operations as a distiller, carries on the business of a distiller on the premises covered by the notice of suspension, or has mash, wort, or beer on such premises, or on any premises connected therewith, or has in his possession or under his control any mash, wort, or beer, with intent to distill the same on such premises; or",
    "withdraws, uses, sells, or otherwise disposes of distilled spirits produced under section 5181 for other than fuel use;",
    "shall be fined not more than $10,000, or imprisoned not more than 5 years, or both, for each such offense.",
    "Whenever on trial for violation of subsection (a)(4) the defendant is shown to have been at the site or place where, and at the time when, the business of a distiller or processor was so engaged in or carried on, such presence of the defendant shall be deemed sufficient evidence to authorize conviction, unless the defendant explains such presence to the satisfaction of the jury (or of the court when tried without jury)."]
  -- US:5603
  | .documentOffenses =>
    ["Any person required by this chapter (other than subchapters F and G) or regulations issued pursuant thereto to keep or file any record, return, report, summary, transcript, or other document, who, with intent to defraud the United States, shall—",
    "fail to keep any such document or to make required entries therein; or",
    "make any false entry in such document; or",
    "cancel, alter, or obliterate any part of such document or any entry therein, or destroy any part of such document or any entry therein; or",
    "hinder or obstruct any internal revenue officer from inspecting any such document or taking any abstracts therefrom; or",
    "fail or refuse to preserve or produce any such document, as required by this chapter or regulations issued pursuant thereto;",
    "or who shall, with intent to defraud the United States, cause or procure the same to be done, shall be fined not more than $10,000, or imprisoned not more than 5 years, or both, for each such offense.",
    "Any person required by this chapter (other than subchapters F and G) or regulations issued pursuant thereto to keep or file any record, return, report, summary, transcript, or other document, who, otherwise than with intent to defraud the United States, shall—",
    "fail to keep any such document or to make required entries therein; or",
    "make any false entry in such document; or",
    "cancel, alter, or obliterate any part of such document or any entry therein, or destroy any part of such document, or any entry therein, except as provided by this title or regulations issued pursuant thereto; or",
    "hinder or obstruct any internal revenue officer from inspecting any such document or taking any abstracts therefrom; or",
    "fail to refuse to preserve or produce any such document, as required by this chapter or regulations issued pursuant thereto;",
    "or who shall, otherwise than with intent to defraud the United States, cause or procure the same to be done, shall be fined not more than $1,000, or imprisoned not more than 1 year, or both, for each such offense."]
  -- US:5604
  | .containerOffenses =>
    ["Any person who shall—",
    "transport, possess, buy, sell, or transfer any distilled spirits unless the immediate container bears the type of closure or other device required by section 5301(d),",
    "with intent to defraud the United States, empty a container bearing the closure or other device required by section 5301(d) without breaking such closure or other device,",
    "empty, or cause to be emptied, any distilled spirits from an immediate container bearing any mark or brand required by law without effacing and obliterating such mark or brand as required by section 5206(d),",
    "place any distilled spirits in any bottle, or reuse any bottle for the purpose of containing distilled spirits, which has once been filled and fitted with a closure or other device under the provisions of this chapter, without removing and destroying such closure or other device,",
    "willfully and unlawfully remove, change, or deface any mark, brand, label, or seal affixed to any case of distilled spirits, or to any bottle contained therein,",
    "with intent to defraud the United States, purchase, sell, receive with intent to transport, or transport any empty cask or package having thereon any mark or brand required by law to be affixed to any cask or package containing distilled spirits, or",
    "change or alter any mark or brand on any cask or package containing distilled spirits, or put into any cask or package spirits of greater strength than is indicated by the inspection mark thereon, or fraudulently use any cask or package having any inspection mark thereon, for the purpose of selling other spirits, or spirits of quantity or quality different from the spirits previously inspected,",
    "shall be fined not more than $10,000 or imprisoned not more than 5 years, or both, for each such offense.",
    "For provisions relating to the authority of internal revenue officers to enforce provisions of this section, see sections 5203, 5557, and 7608."]
  -- US:5607
  | .denaturedOffenses =>
    ["Any person who—",
    "uses denatured distilled spirits withdrawn free of tax under section 5214(a)(1) in the manufacture of any medicinal preparation or flavoring extract in violation of the provisions of section 5273(b)(1) or knowingly sells, or offers for sale, any such medicinal preparation or flavoring extract in violation of section 5273(b)(2); or",
    "knowingly withdraws any denatured distilled spirits free of tax under section 5214(a)(1) for beverage purposes; or",
    "knowingly sells any denatured distilled spirits withdrawn free of tax under section 5214(a)(1), or any articles containing such denatured distilled spirits, for beverage purposes; or",
    "recovers or attempts to recover by redistillation or by any other process or means (except as authorized in section 5223 or in section 5273(c)) any distilled spirits from any denatured distilled spirits withdrawn free of tax under section 5214(a)(1), or from any articles manufactured therefrom, or knowingly uses, sells, conceals, or otherwise disposes of distilled spirits so recovered or redistilled;",
    "shall be fined not more than $10,000, or imprisoned not more than 5 years, or both, for each such offense; and all personal property used in connection with his business, together with the buildings and ground constituting the premises on which such unlawful acts are performed or permitted to be performed shall be forfeited to the United States."]
  -- US:5608
  | .drawbackOffenses =>
    ["Every person who fraudulently claims, or seeks, or obtains an allowance of drawback on any distilled spirits, or fraudulently claims any greater allowance or drawback than the tax actually paid or determined thereon, shall forfeit and pay to the Government of the United States triple the amount wrongfully and fraudulently sought to be obtained, and shall be imprisoned not more than 5 years; and every owner, agent, or master of any vessel or other person who knowingly aids or abets in the fraudulent collection or fraudulent attempts to collect any drawback upon, or knowingly aids or permits any fraudulent change in the spirits so shipped, shall be fined not more than $5,000, or imprisoned not more than 3 years, or both, and the ship or vessel on board of which such shipment was made or pretended to be made shall be forfeited to the United States, whether a conviction of the master or owner be had or otherwise, and proceedings may be had in admiralty by libel for such forfeiture.",
    "Every person who, with intent to defraud the United States, relands within the jurisdiction of the United States any distilled spirits which have been shipped for exportation under the provisions of this chapter, or who receives such relanded distilled spirits, and every person who aids or abets in such relanding or receiving of such spirits, shall be fined not more than $5,000, or imprisoned not more than 3 years, or both; and all distilled spirits so relanded, together with the vessel from which the same were relanded within the jurisdiction of the United States, and all vessels, vehicles, or aircraft used in relanding and removing such distilled spirits, shall be forfeited to the United States."]
  -- US:5609
  | .seizedGoods =>
    ["In the case of seizure elsewhere than on premises qualified under this chapter of any unregistered still, distilling or fermenting equipment or apparatus, or distilling or fermenting material, for any offense involving forfeiture of the same, where it shall be impracticable to remove the same to a place of safe storage from the place where seized, the seizing officer is authorized to destroy the same. In the case of seizure, other than on premises qualified under this chapter or in transit thereto or therefrom, of any distilled spirits on which the tax has not been paid or determined, for any offense involving forfeiture of the same, the seizing officer is authorized to destroy the distilled spirits forthwith. Any destruction under this subsection shall be in the presence of at least one credible witness. The seizing officer shall make such report of said seizure and destruction and take such samples as the Secretary may require.",
    "Within 1 year after destruction made pursuant to subsection (a) the owner of, including any person having an interest in, the property so destroyed may make application to the Secretary for reimbursement of the value of such property. If the claimant establishes to the satisfaction of the Secretary that—",
    "such property had not been used in violation of law; or",
    "any unlawful use of such property had been without his consent or knowledge,",
    "the Secretary shall make an allowance to such claimant not exceeding the value of the property destroyed."]
  -- US:5612
  | .taxpaidRemaining =>
    ["No distilled spirits on which tax has been paid or determined shall be stored or allowed to remain on the bonded premises of any distilled spirits plant, under the penalty of forfeiture of all spirits so found.",
    "Subsection (a) shall not apply in the case of—",
    "distilled spirits in the process of prompt removal from bonded premises on payment or determination of the tax; or",
    "distilled spirits returned to bonded premises in accordance with the provisions of section 5215."]
  -- US:5613
  | .improperPackage =>
    ["All distilled spirits found in any cask or package required by this chapter or any regulation issued pursuant thereto to bear a mark, brand, or identification, which cask or package is not marked, branded, or identified in compliance with this chapter and regulations issued pursuant thereto, shall be forfeited to the United States.",
    "All distilled spirits found in any container which is required by this chapter to bear a closure or other device and which does not bear a closure or other device in compliance with this chapter shall be forfeited to the United States."]
  -- US:5615
  | .propertyForfeiture =>
    ["The following property shall be forfeited to the United States:",
    "Every still or distilling apparatus not registered as required by section 5179, together with all personal property in the possession or custody or under the control of the person required by section 5179 to register the still or distilling apparatus, and found in the building or in any yard or inclosure connected with the building in which such still or distilling apparatus is set up; and",
    "Any still, boiler, or other vessel to be used for the purpose of distilling—",
    "which is removed without notice having been given when required by section 5101(a)(1), or",
    "which is set up without notice having been given when required by section 5101(a)(2); and",
    "Whenever any person carries on the business of a distiller without having given bond as required by law or gives any false, forged, or fraudulent bond; or engages in or carries on the business of a distiller with intent to defraud the United States of the tax on the distilled spirits distilled by him, or any part thereof; or after the time fixed in the notice declaring his intention to suspend work, filed under section 5221(a), carries on the business of a distiller on the premises covered by such notice, or has mash, wort, or beer on such premises, or on any premises connected therewith, or has in his possession or under his control any mash, wort, or beer, with intent to distill the same on such premises—",
    "all distilled spirits or wines, and all stills or other apparatus fit or intended to be used for the distillation or rectification of spirits, or for the compounding of liquors, owned by such person, wherever found; and",
    "all distilled spirits, wines, raw materials for the production of distilled spirits, and personal property found in the distillery or in any building, room, yard, or inclosure connected therewith and used with or constituting a part of the premises; and",
    "all the right, title, and interest of such person in the lot or tract of land on which the distillery is situated; and",
    "all the right, title, and interest in the lot or tract of land on which the distillery is located of every person who knowingly has suffered or permitted the business of a distiller to be there carried on, or has connived at the same; and",
    "all personal property owned by or in possession of any person who has permitted or suffered any building, yard, or inclosure, or any part thereof, to be used for purposes of ingress or egress to or from the distillery, which shall be found in any such building, yard, or inclosure; and",
    "all the right, title, and interest of every person in any premises used for ingress or egress to or from the distillery who knowingly has suffered or permitted such premises to be used for such ingress or egress; and",
    "all distilled spirits in excess of 15 percent of alcohol by volume produced on the premises of a vinegar plant; and",
    "all vinegar or other fluid or other material containing a greater proportion than 2 percent of proof spirits removed from any vinegar plant; and",
    "Whenever any person required by section 5207 to keep or file any record, return, report, summary, transcript, or other document, shall, with intent to defraud the United States—",
    "fail to keep any such document or to make required entries therein; or",
    "make any false entry in such document; or",
    "cancel, alter, or obliterate any part of such document, or any entry therein, or destroy any part of such document, or entry therein; or",
    "hinder or obstruct any internal revenue officer from inspecting any such document or taking any abstracts therefrom; or",
    "fail or refuse to preserve or produce any such document, as required by this chapter or regulations issued pursuant thereto; or",
    "permit any of the acts described in the preceding subparagraphs to be performed;",
    "all interest of such person in the distilled spirits plant where such acts or omissions occur, and in the equipment thereon, and in the lot or tract of land on which such distilled spirits plant stands, and in all personal property on the premises of the distilled spirits plant where such acts or omissions occur, used in the business there carried on; and",
    "All distilled spirits on which the tax has not been paid or determined which have been removed, other than as authorized by law, from the place of manufacture, storage, or instrument of transportation; and",
    "All distilled spirits on which the tax has not been paid or determined as provided by law to which any ingredient or substance has been added for the purpose of creating fictitious proof."]
  -- US:5661
  | .wineOffenses =>
    ["Whoever, with intent to defraud the United States, fails to pay any tax imposed upon wine or violates, or fails to comply with, any provision of subchapter F or subpart C of part I of subchapter A, or regulations issued pursuant thereto, or recovers or attempts to recover any spirits from wine, shall be fined not more than $5,000, or imprisoned not more than 5 years, or both, for each such offense, and all products and materials used in any such violation shall be forfeited to the United States.",
    "Any proprietor of premises subject to the provisions of subchapter F, or any employee or agent of such proprietor, or any other person, who otherwise than with intent to defraud the United States violates or fails to comply with any provision of subchapter F or subpart C of part I of subchapter A, or regulations issued pursuant thereto, or who aids or abets in any such violation, shall be fined not more than $1,000, or imprisoned not more than 1 year, or both, for each such offense."]
  -- US:5674
  | .beerOffenses =>
    ["Any person who brews beer or produces beer shall be fined not more than $1,000, or imprisoned not more than 1 year, or both, unless such beer is brewed or produced in a brewery qualified under subchapter G or such production is exempt from tax under section 5053(e) (relating to beer for personal or family use).",
    "Any brewer or other person who removes or in any way aids in the removal from any brewery of beer without complying with the provisions of this chapter or regulations issued pursuant thereto shall be fined not more than $1,000, or imprisoned not more than 1 year, or both."]
  -- US:5681
  | .signOffenses =>
    ["Every person engaged in distilled spirits operations who fails to post the sign required by section 5180(a) shall be fined not more than $1,000, or imprisoned not more than 1 year, or both.",
    "Every person, other than a distiller, warehouseman, or processor of distilled spirits who has received notice of registration of his plant under the provisions of section 5171(c), or other than a wholesale dealer in liquors who meets the requirements of section 5121(a) and section 5124 (or who is exempt from such requirements by reason of section 5121(b)), who puts up or keeps up any sign indicating that he may lawfully carry on the business of a distiller, warehouseman, or processor of distilled spirits, or wholesale dealer in liquors, as the case may be, shall be fined not more than $1,000, or imprisoned not more than 1 year, or both.",
    "Every person who works in any distilled spirits plant on which no sign required by section 5180(a) is placed or kept, and every person who knowingly receives at, or carries or conveys any distilled spirits to or from any such distilled spirits plant or who knowingly carries or delivers any grain, molasses, or other raw material to any distilled spirits plant on which such a sign is not placed and kept, shall forfeit all vehicles, aircraft, or vessels used in carrying or conveying such property and shall be fined not more than $1,000, or imprisoned not more than 1 year, or both.",
    "Whenever on trial for violation of subsection (c) by working in a distilled spirits plant on which no sign required by section 5180(a) is placed or kept, the defendant is shown to have been present at such premises, such presence of the defendant shall be deemed sufficient evidence to authorize conviction, unless the defendant explains such presence to the satisfaction of the jury (or of the court when tried without jury)."]
  -- US:5684
  | .spiritsArrears =>
    ["Whoever fails to pay any tax imposed by part I of subchapter A at the time prescribed shall, in addition to any other penalty provided in this title, be liable to a penalty of 5 percent of the tax due but unpaid.",
    "The penalties imposed by subsection (a) shall be assessed, collected, and paid in the same manner as taxes, as provided in section 6665(a).",
    "For provisions relating to interest in the case of taxes not paid when due, see section 6601.",
    "For penalty for failure to file tax return or pay tax, see section 6651.",
    "For additional penalties for failure to pay tax, see section 6653.",
    "For penalty for failure to make deposits or for overstatement of deposits, see section 6656.",
    "For penalty for attempt to evade or defeat any tax imposed by this title, see section 7201.",
    "For penalty for willful failure to file return, supply information, or pay tax, see section 7203."]
  -- US:5685
  | .liquorAggravation =>
    ["Whoever, when violating any law of the United States, or of any possession of the United States, or of the District of Columbia, in regard to the manufacture, taxation, or transportation of or traffic in distilled spirits, wines, or beer, or when aiding in any such violation, has in his possession or in his control any device capable of causing emission of gas, smoke, or fumes, and which may be used for the purpose of hindering, delaying, or preventing pursuit or capture, any explosive, or any firearm (as defined in section 5845), except a machine gun, or a shotgun having a barrel or barrels less than 18 inches in length, or a rifle having a barrel or barrels less than 16 inches in length, shall be fined not more than $5,000, or imprisoned not more than 10 years, or both, and all persons engaged in any such violation or in aiding in any such violation shall be held to be in possession or control of such device, firearm, or explosive.",
    "Whoever, when violating any such law, has in his possession or in his control a machine gun, or any shotgun having a barrel or barrels less than 18 inches in length, or a rifle having a barrel or barrels less than 16 inches in length, shall be imprisoned not more than 20 years; and all persons engaged in any such violation or in aiding in any such violation shall be held to be in possession and control of such machine gun, shotgun, or rifle.",
    "Every such firearm or device for emitting gas, smoke, or fumes, and every such explosive, machine gun, shotgun, or rifle, in the possession or control of any person when violating any such law, shall be seized and shall be forfeited and disposed of in the manner provided by section 5872.",
    "As used in this section the term “machine gun” means a machine gun as defined in section 5845(b)."]
  -- US:5686
  | .liquorProperty =>
    ["It shall be unlawful to have or possess any liquor or property intended for use in violating any provision of this chapter or regulations issued pursuant thereto, or which has been so used, and every person so having or possessing or using such liquor or property, shall be fined not more than $5,000, or imprisoned not more than 1 year, or both.",
    "For seizure and forfeiture of liquor and property had, possessed, or used in violation of subsection (a), see section 7302."]
  -- US:5688
  | .liquorDisposal =>
    ["All distilled spirits, wines, and beer forfeited, summarily or by order of court, under any law of the United States, shall be delivered to the Administrator of General Services to be disposed of as hereinafter provided.",
    "The Administrator of General Services shall dispose of all distilled spirits, wines, and beer which have been delivered to him pursuant to paragraph (1)—",
    "by delivery to such Government agencies as, in his opinion, have a need for such distilled spirits, wines, or beer for medicinal, scientific, or mechanical purposes, or for any other official purpose for which appropriated funds may be expended by a Government agency; or",
    "by gifts to such eleemosynary institutions as, in his opinion, have a need for such distilled spirits, wines, or beer for medicinal purposes; or",
    "by destruction.",
    "Except as otherwise provided by law, no distilled spirits, wines, or beer which have been seized under any law of the United States may be disposed of in any manner whatsoever except after forfeiture and as provided in this subsection.",
    "The Administrator of General Services is authorized to make all rules and regulations necessary to carry out the provisions of this subsection.",
    "Nothing in this section shall affect the authority of the Secretary, under the customs or internal revenue laws, to remit or mitigate the forfeiture, or alleged forfeiture, of such distilled spirits, wines, or beer, or the authority of the Secretary, to compromise any civil or criminal case in respect of such distilled spirits, wines, or beer prior to commencement of suit thereon, or the authority of the Secretary to compromise any claim under the customs laws in respect to such distilled spirits, wines, or beer.",
    "Except as provided in section 5243, all distilled spirits sold by order of court, or under process of distraint, shall be sold subject to tax; and the purchaser shall immediately, and before he takes possession of said spirits, pay the tax thereon, pursuant to the applicable provisions of this chapter and in accordance with regulations to be prescribed by the Secretary.",
    "Notwithstanding any provisions of law relating to the return on bond of any vessel or vehicle seized for the violation of any law of the United States, the court having jurisdiction of the subject matter may, in its discretion and upon good cause shown by the United States, refuse to order such return of any such vessel or vehicle to the claimant thereof. As used in this subsection, the word “vessel” includes every description of watercraft used, or capable of being used, as a means of transportation in water or in water and air; and the word “vehicle” includes every animal and description of carriage or other contrivance used, or capable of being used, as a means of transportation on land or through the air."]
  -- US:5701
  | .tobaccoRates =>
    ["On cigars, manufactured in or imported into the United States, there shall be imposed the following taxes:",
    "On cigars, weighing not more than 3 pounds per thousand, $50.33 per thousand;",
    "On cigars weighing more than 3 pounds per thousand, a tax equal to 52.75 percent of the price for which sold but not more than 40.26 cents per cigar.",
    "Cigars not exempt from tax under this chapter which are removed but not intended for sale shall be taxed at the same rate as similar cigars removed for sale.",
    "On cigarettes, manufactured in or imported into the United States, there shall be imposed the following taxes:",
    "On cigarettes, weighing not more than 3 pounds per thousand, $50.33 per thousand;",
    "On cigarettes, weighing more than 3 pounds per thousand, $105.69 per thousand; except that, if more than 6½ inches in length, they shall be taxable at the rate prescribed for cigarettes weighing not more than 3 pounds per thousand, counting each 2¾ inches, or fraction thereof, of the length of each as one cigarette.",
    "On cigarette papers, manufactured in or imported into the United States, there shall be imposed a tax of 3.15 cents for each 50 papers or fractional part thereof; except that, if cigarette papers measure more than 6½ inches in length, they shall be taxable at the rate prescribed, counting each 2¾ inches, or fraction thereof, of the length of each as one cigarette paper.",
    "On cigarette tubes, manufactured in or imported into the United States, there shall be imposed a tax of 6.30 cents for each 50 tubes or fractional part thereof, except that if cigarette tubes measure more than 6½ inches in length, they shall be taxable at the rate prescribed, counting each 2¾ inches, or fraction thereof, of the length of each as one cigarette tube.",
    "On smokeless tobacco, manufactured in or imported into the United States, there shall be imposed the following taxes:",
    "On snuff, $1.51 per pound and a proportionate tax at the like rate on all fractional parts of a pound.",
    "On chewing tobacco, 50.33 cents per pound and a proportionate tax at the like rate on all fractional parts of a pound.",
    "On pipe tobacco, manufactured in or imported into the United States, there shall be imposed a tax of $2.8311 cents per pound (and a proportionate tax at the like rate on all fractional parts of a pound).",
    "On roll-your-own tobacco, manufactured in or imported into the United States, there shall be imposed a tax of $24.78 per pound (and a proportionate tax at the like rate on all fractional parts of a pound).",
    "The taxes imposed by this section on tobacco products and cigarette papers and tubes imported into the United States shall be in addition to any import duties imposed on such articles, unless such import duties are imposed in lieu of internal revenue tax."]
  -- US:5702
  | .tobaccoScope =>
    ["When used in this chapter—",
    "“Cigar” means any roll of tobacco wrapped in leaf tobacco or in any substance containing tobacco (other than any roll of tobacco which is a cigarette within the meaning of subsection (b)(2)).",
    "“Cigarette” means—",
    "any roll of tobacco wrapped in paper or in any substance not containing tobacco, and",
    "any roll of tobacco wrapped in any substance containing tobacco which, because of its appearance, the type of tobacco used in the filler, or its packaging and labeling, is likely to be offered to, or purchased by, consumers as a cigarette described in paragraph (1).",
    "“Tobacco products” means cigars, cigarettes, smokeless tobacco, pipe tobacco, and roll-your-own tobacco.",
    "“Manufacturer of tobacco products” means any person who manufactures cigars, cigarettes, smokeless tobacco, pipe tobacco, or roll-your-own tobacco, except that such term shall not include—",
    "a person who produces cigars, cigarettes, smokeless tobacco, pipe tobacco, or roll-your-own tobacco solely for the person’s own personal consumption or use, and",
    "a proprietor of a customs bonded manufacturing warehouse with respect to the operation of such warehouse.",
    "Such term shall include any person who for commercial purposes makes available for consumer use (including such consumer’s personal consumption or use under paragraph (1)) a machine capable of making cigarettes, cigars, or other tobacco products. A person making such a machine available for consumer use shall be deemed the person making the removal as defined by subsection (j) with respect to any tobacco products manufactured by such machine. A person who sells a machine directly to a consumer at retail for a consumer’s personal home use is not making a machine available for commercial purposes if such machine is not used at a retail premises and is designed to produce tobacco products only in personal use quantities.",
    "“Cigarette paper” means paper, or any other material except tobacco, prepared for use as a cigarette wrapper.",
    "“Cigarette tube” means cigarette paper made into a hollow cylinder for use in making cigarettes.",
    "“Manufacturer of cigarette papers and tubes” means any person who manufactures cigarette paper, or makes up cigarette paper into tubes, except for his own personal use or consumption.",
    "“Export warehouse” means a bonded internal revenue warehouse for the storage of tobacco products or cigarette papers or tubes or any processed tobacco, upon which the internal revenue tax has not been paid, for subsequent shipment to a foreign country, Puerto Rico, the Virgin Islands, or a possession of the United States, or for consumption beyond the jurisdiction of the internal revenue laws of the United States.",
    "“Export warehouse proprietor” means any person who operates an export warehouse.",
    "“Removal” or “remove” means the removal of tobacco products or cigarette papers or tubes, or any processed tobacco, from the factory or from internal revenue bond under section 5704, as the Secretary shall by regulation prescribe, or release from customs custody, and shall also include the smuggling or other unlawful importation of such articles into the United States.",
    "“Importer” means any person in the United States to whom nontaxpaid tobacco products or cigarette papers or tubes, or any processed tobacco, manufactured in a foreign country, Puerto Rico, the Virgin Islands, or a possession of the United States are shipped or consigned; any person who removes cigars or cigarettes for sale or consumption in the United States from a customs bonded manufacturing warehouse; and any person who smuggles or otherwise unlawfully brings tobacco products or cigarette papers or tubes, or any processed tobacco, into the United States.",
    "In determining price for purposes of section 5701(a)(2)—",
    "there shall be included any charge incident to placing the article in condition ready for use,",
    "there shall be excluded—",
    "the amount of the tax imposed by this chapter or section 7652, and",
    "if stated as a separate charge, the amount of any retail sales tax imposed by any State or political subdivision thereof or the District of Columbia, whether the liability for such tax is imposed on the vendor or vendee, and",
    "rules similar to the rules of section 4216(b) shall apply.",
    "The term “smokeless tobacco” means any snuff or chewing tobacco.",
    "The term “snuff” means any finely cut, ground, or powdered tobacco that is not intended to be smoked.",
    "The term “chewing tobacco” means any leaf tobacco that is not intended to be smoked.",
    "The term “pipe tobacco” means any tobacco which, because of its appearance, type, packaging, or labeling, is suitable for use and likely to be offered to, or purchased by, consumers as tobacco to be smoked in a pipe.",
    "The term “roll-your-own tobacco” means any tobacco which, because of its appearance, type, packaging, or labeling, is suitable for use and likely to be offered to, or purchased by, consumers as tobacco for making cigarettes or cigars, or for use as wrappers thereof.",
    "The term “manufacturer of processed tobacco” means any person who processes any tobacco other than tobacco products.",
    "The processing of tobacco shall not include the farming or growing of tobacco or the handling of tobacco solely for sale, shipment, or delivery to a manufacturer of tobacco products or processed tobacco."]
  -- US:5703
  | .tobaccoCollection =>
    ["The manufacturer or importer of tobacco products and cigarette papers and tubes shall be liable for the taxes imposed thereon by section 5701.",
    "When tobacco products and cigarette papers and tubes are transferred, without payment of tax, pursuant to section 5704, the liability for tax shall be transferred in accordance with the provisions of this paragraph. When tobacco products and cigarette papers and tubes are transferred between the bonded premises of manufacturers and export warehouse proprietors, the transferee shall become liable for the tax upon receipt by him of such articles, and the transferor shall thereupon be relieved of his liability for such tax. When tobacco products and cigarette papers and tubes are released in bond from customs custody for transfer to the bonded premises of a manufacturer of tobacco products or cigarette papers and tubes, the transferee shall become liable for the tax on such articles upon release from customs custody, and the importer shall thereupon be relieved of his liability for such tax. All provisions of this chapter applicable to tobacco products and cigarette papers and tubes in bond shall be applicable to such articles returned to bond upon withdrawal from the market or returned to bond after previous removal for a tax-exempt purpose.",
    "The taxes imposed by section 5701 shall be determined at the time of removal of the tobacco products and cigarette papers and tubes. Such taxes shall be paid on the basis of return. The Secretary shall, by regulations, prescribe the period or the event for which such return shall be made and the information to be furnished on such return. Any postponement under this subsection of the payment of taxes determined at the time of removal shall be conditioned upon the filing of such additional bonds, and upon compliance with such requirements, as the Secretary may prescribe for the protection of the revenue. The Secretary may, by regulations, require payment of tax on the basis of a return prior to removal of the tobacco products and cigarette papers and tubes where a person defaults in the postponed payment of tax on the basis of a return under this subsection or regulations prescribed thereunder. All administrative and penalty provisions of this title, insofar as applicable, shall apply to any tax imposed by section 5701.",
    "Except as otherwise provided in this paragraph, in the case of taxes on tobacco products and cigarette papers and tubes removed during any semimonthly period under bond for deferred payment of tax, the last day for payment of such taxes shall be the 14th day after the last day of such semimonthly period.",
    "In the case of tobacco products and cigarette papers and tubes which are imported into the United States—",
    "The last day for payment of tax shall be the 14th day after the last day of the semimonthly period during which the article is entered into the customs territory of the United States.",
    "Except as provided in clause (iv), in the case of an entry for warehousing, the last day for payment of tax shall not be later than the 14th day after the last day of the semimonthly period during which the article is removed from the 1st such warehouse.",
    "Except as provided in clause (iv) and in regulations prescribed by the Secretary, articles brought into a foreign trade zone shall, notwithstanding any other provision of law, be treated for purposes of this subsection as if such zone were a single customs warehouse.",
    "Clauses (ii) and (iii) shall not apply to any article which is shown to the satisfaction of the Secretary to be destined for export.",
    "In the case of tobacco products and cigarette papers and tubes which are brought into the United States from Puerto Rico, the last day for payment of tax shall be the 14th day after the last day of the semimonthly period during which the article is brought into the United States.",
    "Notwithstanding the preceding provisions of this paragraph, the taxes on tobacco products and cigarette papers and tubes for the period beginning on September 16 and ending on September 26 shall be paid not later than September 29.",
    "The requirement of clause (i) shall be treated as met if the amount paid not later than September 29 is not less than 11 ⁄ 15 of the taxes on tobacco products and cigarette papers and tubes for the period beginning on September 1 and ending on September 15.",
    "In the case of payments not required to be made by electronic funds transfer, clauses (i) and (ii) shall be applied by substituting “September 25” for “September 26”, “September 28” for “September 29”, and “⅔” for “ 11 ⁄ 15 ”.",
    "Notwithstanding section 7503, if, but for this subparagraph, the due date under this paragraph would fall on a Saturday, Sunday, or a legal holiday (as defined in section 7503), such due date shall be the immediately preceding day which is not a Saturday, Sunday, or such a holiday (or the immediately following day where the due date described in subparagraph (D) falls on a Sunday).",
    "In the case of any tobacco products, cigarette paper, or cigarette tubes manufactured in the United States at any place other than the premises of a manufacturer of tobacco products, cigarette paper, or cigarette tubes that has filed the bond and obtained the permit required under this chapter, tax shall be due and payable immediately upon manufacture.",
    "Any person who in any 12-month period, ending December 31, was liable for a gross amount equal to or exceeding $5,000,000 in taxes imposed on tobacco products and cigarette papers and tubes by section 5701 (or 7652) shall pay such taxes during the succeeding calendar year by electronic fund transfer (as defined in section 5061(e)(2)) to a Federal Reserve Bank. Rules similar to the rules of section 5061(e)(3) shall apply to the $5,000,000 amount specified in the preceding sentence.",
    "The Secretary may authorize Federal Reserve banks, and incorporated banks or trust companies which are depositaries or financial agents of the United States, to receive any tax imposed by this chapter, in such manner, at such times, and under such conditions as he may prescribe; and he shall prescribe the manner, time, and condition under which the receipt of such tax by such banks and trust companies is to be treated as payment for tax purposes.",
    "Whenever any tax required to be paid by this chapter is not paid in full at the time required for such payment, it shall be the duty of the Secretary, subject to the limitations prescribed in section 6501, on proof satisfactory to him, to determine the amount of tax which has been omitted to be paid, and to make an assessment therefor against the person liable for the tax. The tax so assessed shall be in addition to the penalties imposed by law for failure to pay such tax when required. Except in cases where delay may jeopardize collection of the tax, or where the amount is nominal or the result of an evident mathematical error, no such assessment shall be made until and after the person liable for the tax has been afforded reasonable notice and opportunity to show cause, in writing, against such assessment."]
  -- US:5704
  | .tobaccoRelease =>
    ["Tobacco products may be furnished by a manufacturer of such products, without payment of tax, for use or consumption by employees or for experimental purposes, in such quantities, and in such manner as the Secretary shall by regulation prescribed.",
    "A manufacturer or export warehouse proprietor may transfer tobacco products and cigarette papers and tubes, without payment of tax, to the bonded premises of another manufacturer or export warehouse proprietor, or remove such articles, without payment of tax, for shipment to a foreign country, Puerto Rico, the Virgin Islands, or a possession of the United States, or for consumption beyond the jurisdiction of the internal revenue laws of the United States; and manufacturers may similarly remove such articles for use of the United States; in accordance with such regulations and under such bonds as the Secretary shall prescribe. Tobacco products and cigarette papers and tubes may not be transferred or removed under this subsection unless such products or papers and tubes bear such marks, labels, or notices as the Secretary shall by regulations prescribe.",
    "Tobacco products and cigarette papers and tubes, imported or brought into the United States, may be released from customs custody, without payment of tax, for delivery to the proprietor of an export warehouse, or to a manufacturer of tobacco products or cigarette papers and tubes if such articles are not put up in packages, in accordance with such regulations and under such bond as the Secretary shall prescribe.",
    "Tobacco products and cigarette papers and tubes classifiable under item 804.00 of title I of the Tariff Act of 1930 (relating to duty on certain articles previously exported and returned) may be released from customs custody, without payment of that part of the duty attributable to the internal revenue tax for delivery to the original manufacturer of such tobacco products or cigarette papers and tubes or to the proprietor of an export warehouse authorized by such manufacturer to receive such articles, in accordance with such regulations and under such bond as the Secretary shall prescribe. Upon such release such products, papers, and tubes shall be subject to this chapter as if they had not been exported or otherwise removed from internal-revenue bond."]
  -- US:5705
  | .tobaccoLoss =>
    ["Credit or refund of any tax imposed by this chapter or section 7652 shall be allowed or made (without interest) to the manufacturer, importer, or export warehouse proprietor, on proof satisfactory to the Secretary that the claimant manufacturer, importer, or export warehouse proprietor has paid the tax on tobacco products and cigarette papers and tubes withdrawn by him from the market; or on such articles lost (otherwise than by theft) or destroyed, by fire, casualty, or act of God, while in the possession of ownership of the claimant.",
    "If the tax has not yet been paid on tobacco products and cigarette papers and tubes provided to have been withdrawn from the market or lost or destroyed as aforesaid, relief from the tax on such articles may be extended upon the filing of a claim for allowance therefor in accordance with such regulations as the Secretary shall prescribe.",
    "Any claim for credit or refund of tax under this section shall be filed within 6 months after the date of the withdrawal from the market, loss, or destruction of the articles to which the claim relates, and shall be in such form and contain such information as the Secretary shall by regulations prescribe."]
  -- US:5711
  | .tobaccoBond =>
    ["Every person, before commencing business as a manufacturer of tobacco products or cigarette papers and tubes, or as an export warehouse proprietor, shall file such bond, conditioned upon compliance with this chapter and regulations issued thereunder, in such form, amount, and manner as the Secretary shall by regulation prescribe. A new or additional bond may be required whenever the Secretary considers such action necessary for the protection of the revenue.",
    "No person shall engage in such business until he receives notice of approval of such bond. A bond may be disapproved, upon notice to the principal on the bond, if the Secretary determines that the bond is not adequate to protect the revenue.",
    "Any bond filed hereunder may be canceled, upon notice to the principal on the bond, whenever the Secretary determines that the bond no longer adequately protects the revenue."]
  -- US:5712
  | .tobaccoApplicant =>
    ["Every person, before commencing business as a manufacturer or importer of tobacco products or processed tobacco or as an export warehouse proprietor, and at such other time as the Secretary shall by regulation prescribe, shall make application for the permit provided for in section 5713. The application shall be in such form as the Secretary shall prescribe and shall set forth, truthfully and accurately, the information called for on the form. Such application may be rejected and the permit denied if the Secretary, after notice and opportunity for hearing, find that—",
    "the premises on which it is proposed to conduct the business are not adequate to protect the revenue;",
    "the activity proposed to be carried out at such premises does not meet such minimum capacity or activity requirements as the Secretary may prescribe, 1 1 So in original. The comma probably should be a semicolon. or",
    "such person (including, in the case of a corporation, any officer, director, or principal stockholder and, in the case of a partnership, a partner)—",
    "is, by reason of his business experience, financial standing, or trade connections or by reason of previous or current legal proceedings involving a felony violation of any other provision of Federal criminal law relating to tobacco products, processed tobacco, cigarette paper, or cigarette tubes, not likely to maintain operations in compliance with this chapter,",
    "has been convicted of a felony violation of any provision of Federal or State criminal law relating to tobacco products, processed tobacco, cigarette paper, or cigarette tubes, or",
    "has failed to disclose any material information required or made any material false statement in the application therefor."]
  -- US:5713
  | .tobaccoPermit =>
    ["A person shall not engage in business as a manufacturer or importer of tobacco products or processed tobacco or as an export warehouse proprietor without a permit to engage in such business. Such permit, conditioned upon compliance with this chapter and regulations issued thereunder, shall be issued in such form and in such manner as the Secretary shall by regulation prescribe, to every person properly qualified under sections 5711 and 5712. A new permit may be required at such other time as the Secretary shall by regulation prescribe.",
    "If the Secretary has reason to believe that any person holding a permit—",
    "has not in good faith complied with this chapter, or with any other provision of this title involving intent to defraud,",
    "has violated the conditions of such permit,",
    "has failed to disclose any material information required or made any material false statement in the application for such permit,",
    "has failed to maintain his premises in such manner as to protect the revenue,",
    "is, by reason of previous or current legal proceedings involving a felony violation of any other provision of Federal criminal law relating to tobacco products, processed tobacco, cigarette paper, or cigarette tubes, not likely to maintain operations in compliance with this chapter, or",
    "has been convicted of a felony violation of any provision of Federal or State criminal law relating to tobacco products, processed tobacco, cigarette paper, or cigarette tubes,",
    "the Secretary shall issue an order, stating the facts charged, citing such person to show cause why his permit should not be suspended or revoked.",
    "If, after hearing, the Secretary finds that such person has not shown cause why his permit should not be suspended or revoked, such permit shall be suspended for such period as the Secretary deems proper or shall be revoked."]
  -- US:5723
  | .tobaccoLabels =>
    ["All tobacco products, processed tobacco, and cigarette papers and tubes shall, before removal, be put up in such packages as the Secretary shall by regulation prescribe.",
    "Every package of tobacco products, processed tobacco, or cigarette papers or tubes shall, before removal, bear the marks, labels, and notices if any, that the Secretary by regulation prescribes.",
    "No certificate, coupon, or other device purporting to be or to represent a ticket, chance, share, or an interest in, or dependent on, the event of a lottery shall be contained in, attached to, or stamped, marked, written, or printed on any package of tobacco products, processed tobacco, or cigarette papers or tubes.",
    "No indecent or immoral picture, print, or representation shall be contained in, attached to, or stamped, marked, written, or printed on any package of tobacco products, processed tobacco, or cigarette papers or tubes.",
    "Tobacco products furnished by manufacturers of such products for use or consumption by their employees, or for experimental purposes, and tobacco products, processed tobacco, and cigarette papers and tubes transferred to the bonded premises of another manufacturer or export warehouse proprietor or released in bond from customs custody for deliver to a manufacturer of tobacco products, processed tobacco, or cigarette papers and tubes, may be exempted from subsection (a) and (b) in accordance with such regulations as the Secretary shall prescribe."]
  -- US:5731
  | .tobaccoSiteTax =>
    ["Every person engaged in business as—",
    "a manufacturer of tobacco products,",
    "a manufacturer of cigarette papers and tubes, or",
    "an export warehouse proprietor,",
    "shall pay a tax of $1,000 per year in respect of each premises at which such business is carried on.",
    "Subsection (a) shall be applied by substituting “$500” for “$1,000” with respect to any taxpayer the gross receipts of which (for the most recent taxable year ending before the 1st day of the taxable period to which the tax imposed by subsection (a) relates) are less than $500,000.",
    "All persons treated as 1 taxpayer under section 5061(e)(3) shall be treated as 1 taxpayer for purposes of paragraph (1).",
    "For purposes of paragraph (1), rules similar to the rules of subparagraphs (B) and (C) of section 448(c)(3) shall apply.",
    "Any person engaged in a business referred to in subsection (a) who willfully fails to pay the tax imposed by subsection (a) shall be fined not more than $5,000, or imprisoned not more than 2 years, or both, for each such offense."]
  -- US:5732
  | .tobaccoSpecialPayment =>
    ["No person shall be engaged in or carry on any trade or business subject to tax under this subchapter until he has paid the special tax therefor.",
    "All special taxes under this subchapter shall be imposed as of on the first day of July in each year, or on commencing any trade or business on which such tax is imposed. In the former case the tax shall be reckoned for 1 year, and in the latter case it shall be reckoned proportionately, from the first day of the month in which the liability to a special tax commenced, to and including the 30th day of June following.",
    "The special taxes imposed by this subchapter shall be paid on the basis of a return under such regulations as the Secretary shall prescribe.",
    "After receiving a properly executed return and remittance of any special tax imposed by this subchapter, the Secretary shall issue to the taxpayer an appropriate stamp as a receipt denoting payment of the tax. This paragraph shall not apply in the case of a return covering liability for a past period."]
  -- US:5733
  | .tobaccoSpecialPlaces =>
    ["Any number of persons doing business in partnership at any one place shall be required to pay but one special tax.",
    "Whenever more than one of the pursuits or occupations described in this subchapter are carried on in the same place by the same person at the same time, except as otherwise provided in this subchapter, the tax shall be paid for each according to the rates severally prescribed.",
    "The payment of a special tax imposed by this subchapter shall not exempt from an additional special tax the person carrying on a trade or business in any other place than that stated in the register kept in the office of the official in charge of the internal revenue district.",
    "Nothing contained in paragraph (1) shall require a special tax for the storage of tobacco products and cigarette papers and tubes at a location other than the place where tobacco products and cigarette papers and tubes are sold or offered for sale.",
    "The term “place” as used in this section means the entire office, plant or area of the business in any one location under the same proprietorship; and passageways, streets, highways, rail crossings, waterways, or partitions dividing the premises, shall not be deemed sufficient separation to require additional special tax, if the various divisions are otherwise contiguous.",
    "Certain persons, other than the person who has paid the special tax under this subchapter for the carrying on of any business at any place, may secure the right to carry on, without incurring additional special tax, the same business at the same place for the remainder of the taxable period for which the special tax was paid. The persons who may secure such right are:",
    "the surviving spouse or child, or executor or administrator or other legal representative, of a deceased taxpayer;",
    "a husband or wife succeeding to the business of his or her living spouse;",
    "a receiver or trustee in bankruptcy, or an assignee for benefit of creditors; and",
    "the partner or partners remaining after death or withdrawal of a member of a partnership.",
    "When any person moves to any place other than the place for which special tax was paid for the carrying on of any business, he may secure the right to carry on, without incurring additional special tax, the same business at his new location for the remainder of the taxable period for which the special tax was paid. To secure the right to carry on the business without incurring additional special tax, the successor, or the person relocating his business, must register the succession or relocation with the Secretary in accordance with regulations prescribed by the Secretary.",
    "Any tax imposed by this subchapter shall apply to any agency or instrumentality of the United States unless such agency or instrumentality is granted by statute a specific exemption from such tax."]
  -- US:5751
  | .removedTobacco =>
    ["No person shall—",
    "with intent to defraud the United States, purchase, receive, possess, offer for sale, or sell or otherwise dispose of, after removal, any tobacco products or cigarette papers or tubes—",
    "upon which the tax has not been paid or determined in the manner and at the time prescribed by this chapter or regulations thereunder; or",
    "which, after removal without payment of tax pursuant to section 5704, have been diverted from the applicable purpose or use specified in that section; or",
    "with intent to defraud the United States, purchase, receive, possess, offer for sale, or sell or otherwise dispose of, after removal, any tobacco products or cigarette papers or tubes, which are not put up in packages as required under section 5723 or which are put up in packages not bearing the marks, labels, and notices, as required under such section; or",
    "otherwise than with intent to defraud the United States, purchase, receive, possess, offer for sale, or sell or otherwise dispose of, after removal, any tobacco products or cigarette papers or tubes, which are not put up in packages as required under section 5723 or which are put up in packages not bearing the marks, labels, and notices, as required under such section. This paragraph shall not prevent the sale or delivery of tobacco products or cigarette papers or tubes directly to consumers from proper packages, nor apply to such articles when so sold or delivered.",
    "Any person who possesses tobacco products or cigarette papers or tubes in violation of subsection (a)(1) or (a)(2) shall be liable for a tax equal to the tax on such articles."]
  -- US:5754
  | .exportTobacco =>
    ["Tobacco products and cigarette papers and tubes manufactured in the United States and labeled for exportation under this chapter—",
    "may be transferred to or removed from the premises of a manufacturer or an export warehouse proprietor only if such articles are being transferred or removed without tax in accordance with section 5704;",
    "may be imported or brought into the United States, after their exportation, only if such articles either are eligible to be released from customs custody with the partial duty exemption provided in section 5704(d) or are returned to the original manufacturer of such article as provided in section 5704(c); and",
    "may not be sold or held for sale for domestic consumption in the United States unless such articles are removed from their export packaging and repackaged by the original manufacturer into new packaging that does not contain an export label.",
    "This section shall apply to articles labeled for export even if the packaging or the appearance of such packaging to the consumer of such articles has been modified or altered by a person other than the original manufacturer so as to remove or conceal or attempt to remove or conceal (including by the placement of a sticker over) any export label.",
    "For purposes of this section, section 5704(d), section 5761, and such other provisions as the Secretary may specify by regulations, references to exportation shall be treated as including a reference to shipment to the Commonwealth of Puerto Rico.",
    "For purposes of this section, an article is labeled for export or contains an export label if it bears the mark, label, or notice required under section 5704(b).",
    "For exception to this section for personal use, see section 5761(d).",
    "For civil penalties related to violations of this section, see section 5761(c).",
    "For a criminal penalty applicable to any violation of this section, see section 5762(b).",
    "For forfeiture provisions related to violations of this section, see section 5761(c)."]
  -- US:5761
  | .tobaccoAssessment =>
    ["Whoever willfully omits, neglects, or refuses to comply with any duty imposed upon him by this chapter, or to do, or cause to be done, any of the things required by this chapter, or does anything prohibited by this chapter, shall in addition to any other penalty provided in this title, be liable to a penalty of $1,000, to be recovered, with costs of suit, in a civil action, except where a penalty under subsection (b) or (c) or under section 6651 or 6653 or part II of subchapter A of chapter 68 may be collected from such person by assessment.",
    "Whoever fails to pay any tax imposed by this chapter at the time prescribed by law or regulations, shall, in addition to any other penalty provided in this title, be liable to a penalty of 5 percent of the tax due but unpaid.",
    "Except as provided in subsections (b) and (d) of section 5704—",
    "every person who sells, relands, or receives within the jurisdiction of the United States any tobacco products or cigarette papers or tubes which have been labeled or shipped for exportation under this chapter,",
    "every person who sells or receives such relanded tobacco products or cigarette papers or tubes, and",
    "every person who aids or abets in such selling, relanding, or receiving,",
    "shall, in addition to the tax and any other penalty provided in this title, be liable for a penalty equal to the greater of $1,000 or 5 times the amount of the tax imposed by this chapter. All tobacco products and cigarette papers and tubes relanded within the jurisdiction of the United States shall be forfeited to the United States and destroyed. All vessels, vehicles, and aircraft used in such relanding or in removing such products, papers, and tubes from the place where relanded, shall be forfeited to the United States. This subsection and section 5754 shall not apply to any person who relands or receives tobacco products in the quantity allowed entry free of tax and duty under subchapter IV of chapter 98 of the Harmonized Tariff Schedule of the United States. No quantity of tobacco products other than the quantity referred to in the preceding sentence may be relanded or received as a personal use quantity.",
    "No quantity of tobacco products other than the quantity referred to in paragraph (2) may be relanded or received as a personal use quantity.",
    "Subsection (c) and section 5754 shall not apply to any person who relands or receives tobacco products in the quantity allowed entry free of tax and duty under chapter 98 of the Harmonized Tariff Schedule of the United States, and such person may voluntarily relinquish to the Secretary at the time of entry any excess of such quantity without incurring the penalty under subsection (c).",
    "Paragraph (2) shall not apply to any tobacco product sold in connection with a delivery sale.",
    "For purposes of subparagraph (A), the term “delivery sale” means any sale of a tobacco product to a consumer if—",
    "the consumer submits the order for such sale by means of a telephone or other method of voice transmission, the mail, or the Internet or other online service, or the seller is otherwise not in the physical presence of the buyer when the request for purchase or order is made, or",
    "the tobacco product is delivered by use of a common carrier, private delivery service, or the mail, or the seller is not in the physical presence of the buyer when the buyer obtains personal possession of the tobacco product.",
    "The penalties imposed by subsections (b) and (c) shall be assessed, collected, and paid in the same manner as taxes, as provided in section 6665(a).",
    "For penalty for failure to make deposits or for over­statement of deposits, see section 6656."]
  -- US:5762
  | .tobaccoProceeding =>
    ["Whoever, with intent to defraud the United States—",
    "Engages in business as a manufacturer or importer of tobacco products or cigarette papers and tubes, or as an export warehouse proprietor, without filing the bond and obtaining the permit where required by this chapter or regulations thereunder; or",
    "Fails to keep or make any record, return, report, or inventory, or keeps or makes any false or fraudulent record, return, report, or inventory, required by this chapter or regulations thereunder; or",
    "Refuses to pay any tax imposed by this chapter, or attempts in any manner to evade or defeat the tax or the payment thereof; or",
    "Removes, contrary to this chapter or regulations thereunder, any tobacco products or cigarette papers or tubes subject to tax under this chapter; or",
    "Violates any provision of section 5751(a)(1) or (a)(2); or",
    "Violates any provision of section 5752;",
    "shall, for each such offense, be fined not more than $10,000, or imprisoned not more than 5 years, or both.",
    "Whoever, otherwise than as provided in subsection (a), violates any provision of this chapter, or of regulations prescribed thereunder, shall, for each such offense, be fined not more than $1,000, or imprisoned not more than 1 year, or both."]
  -- US:5763
  | .seizedTobacco =>
    ["All tobacco products and cigarette papers and tubes which, after removal, are possessed with intent to defraud the United States shall be forfeited to the United States.",
    "All tobacco products and cigarette papers and tubes not in packages as required under section 5723 or which are in packages not bearing the marks, labels, and notices, as required under such section, which, after removal, are possessed otherwise than with intent to defraud the United States, shall be forfeited to the United States. This paragraph shall not apply to tobacco products or cigarette papers or tubes sold or delivered directly to consumers from proper packages.",
    "All tobacco products and cigarette papers and tubes, packages, machinery, fixtures, equipment, and all other materials and personal property on the premises of any qualified manufacturer or importer of tobacco products or cigarette papers and tubes, or export warehouse proprietor, who, with intent to defraud the United States, fails to keep or make any record, return, report, or inventory, or keeps or makes any false or fraudulent record, return, report, or inventory, required by this chapter; or refuses to pay any tax imposed by this chapter, or attempts in any manner to evade or defeat the tax or the payment thereof; or removes, contrary to any provision of this chapter, any article subject to tax under this chapter, shall be forfeited to the United States.",
    "All tobacco products, cigarette papers and tubes, machinery, fixtures, equipment, and other materials and personal property on the premises of any person engaged in business as a manufacturer or importer of tobacco products or cigarette papers and tubes, or export warehouse proprietor, without filing the bond or obtaining the permit, as required by this chapter, together with all his right, title, and interest in the building in which such business is conducted, and the lot or tract of ground on which the building is located, shall be forfeited to the United States.",
    "All property intended for use in violating the provisions of this chapter, or regulations thereunder, or which has been so used, shall be forfeited to the United States as provided in section 7302."]
  -- US:5801
  | .chapter53Occupation =>
    ["On 1st engaging in business and thereafter on or before July 1 of each year, every importer, manufacturer, and dealer in firearms shall pay a special (occupational) tax for each place of business at the following rates:",
    "Importers and manufacturers: $1,000 a year or fraction thereof.",
    "Dealers: $500 a year or fraction thereof.",
    "Paragraph (1) of subsection (a) shall be applied by substituting “$500” for “$1,000” with respect to any taxpayer the gross receipts of which (for the most recent taxable year ending before the 1st day of the taxable period to which the tax imposed by subsection (a) relates) are less than $500,000.",
    "All persons treated as 1 taxpayer under section 5061(e)(3) shall be treated as 1 taxpayer for purposes of paragraph (1).",
    "For purposes of paragraph (1), rules similar to the rules of subparagraphs (B) and (C) of section 448(c)(3) shall apply."]
  -- US:5811
  | .chapter53TransferTax =>
    ["There shall be levied, collected, and paid on firearms transferred a tax at the rate of—",
    "$200 for each firearm transferred in the case of a machinegun or a destructive device, and",
    "$0 for any firearm transferred which is not described in paragraph (1).",
    "The tax imposed by subsection (a) of this section shall be paid by the transferor.",
    "The tax imposed by subsection (a) of this section shall be payable by the appropriate stamps prescribed for payment by the Secretary."]
  -- US:5812
  | .chapter53Approval =>
    ["A firearm shall not be transferred unless (1) the transferor of the firearm has filed with the Secretary a written application, in duplicate, for the transfer and registration of the firearm to the transferee on the application form prescribed by the Secretary; (2) any tax payable on the transfer is paid as evidenced by the proper stamp affixed to the original application form; (3) the transferee is identified in the application form in such manner as the Secretary may by regulations prescribe, except that, if such person is an individual, the identification must include his fingerprints and his photograph; (4) the transferor of the firearm is identified in the application form in such manner as the Secretary may by regulations prescribe; (5) the firearm is identified in the application form in such manner as the Secretary may by regulations prescribe; and (6) the application form shows that the Secretary has approved the transfer and the registration of the firearm to the transferee. Applications shall be denied if the transfer, receipt, or possession of the firearm would place the transferee in violation of law.",
    "The transferee of a firearm shall not take possession of the firearm unless the Secretary has approved the transfer and registration of the firearm to the transferee as required by subsection (a) of this section."]
  -- US:5821
  | .chapter53MakingTax =>
    ["There shall be levied, collected, and paid upon the making of a firearm a tax at the rate of—",
    "$200 for each firearm made in the case of a machinegun or a destructive device, and",
    "$0 for any firearm made which is not described in paragraph (1).",
    "The tax imposed by subsection (a) of this section shall be paid by the person making the firearm.",
    "The tax imposed by subsection (a) of this section shall be payable by the stamp prescribed for payment by the Secretary."]
  -- US:5841
  | .chapter53Registry =>
    ["The Secretary shall maintain a central registry of all firearms in the United States which are not in the possession or under the control of the United States. This registry shall be known as the National Firearms Registration and Transfer Record. The registry shall include—",
    "identification of the firearm;",
    "date of registration; and",
    "identification and address of person entitled to possession of the firearm.",
    "Each manufacturer, importer, and maker shall register each firearm he manufactures, imports, or makes. Each firearm transferred shall be registered to the transferee by the transferor.",
    "Each manufacturer shall notify the Secretary of the manufacture of a firearm in such manner as may by regulations be prescribed and such notification shall effect the registration of the firearm required by this section. Each importer, maker, and transferor of a firearm shall, prior to importing, making, or transferring a firearm, obtain authorization in such manner as required by this chapter or regulations issued thereunder to import, make, or transfer the firearm, and such authorization shall effect the registration of the firearm required by this section.",
    "A person shown as possessing a firearm by the records maintained by the Secretary pursuant to the National Firearms Act in force on the day immediately prior to the effective date of the National Firearms Act of 1968 1 1 So in original. See References in Text notes below. shall be considered to have registered under this section the firearms in his possession which are disclosed by that record as being in his possession.",
    "A person possessing a firearm registered as required by this section shall retain proof of registration which shall be made available to the Secretary upon request."]
  -- US:5842
  | .chapter53Identity =>
    ["Each manufacturer and importer and anyone making a firearm shall identify each firearm, other than a destructive device, manufactured, imported, or made by a serial number which may not be readily removed, obliterated, or altered, the name of the manufacturer, importer, or maker, and such other identification as the Secretary may by regulations prescribe.",
    "Any person who possesses a firearm, other than a destructive device, which does not bear the serial number and other information required by subsection (a) of this section shall identify the firearm with a serial number assigned by the Secretary and any other information the Secretary may by regulations prescribe.",
    "Any firearm classified as a destructive device shall be identified in such manner as the Secretary may by regulations prescribe."]
  -- US:5844
  | .chapter53Import =>
    ["No firearm shall be imported or brought into the United States or any territory under its control or jurisdiction unless the importer establishes, under regulations as may be prescribed by the Secretary, that the firearm to be imported or brought in is—",
    "being imported or brought in for the use of the United States or any department, independent establishment, or agency thereof or any State or possession or any political subdivision thereof; or",
    "being imported or brought in for scientific or research purposes; or",
    "being imported or brought in solely for testing or use as a model by a registered manufacturer or solely for use as a sample by a registered importer or registered dealer;",
    "except that, the Secretary may permit the conditional importation or bringing in of a firearm for examination and testing in connection with classifying the firearm."]
  -- US:5845
  | .chapter53Scope =>
    ["For the purpose of this chapter—",
    "The term “firearm” means (1) a shotgun having a barrel or barrels of less than 18 inches in length; (2) a weapon made from a shotgun if such weapon as modified has an overall length of less than 26 inches or a barrel or barrels of less than 18 inches in length; (3) a rifle having a barrel or barrels of less than 16 inches in length; (4) a weapon made from a rifle if such weapon as modified has an overall length of less than 26 inches or a barrel or barrels of less than 16 inches in length; (5) any other weapon, as defined in subsection (e); (6) a machinegun; (7) any silencer (as defined in section 921 of title 18 , United States Code); and (8) a destructive device. The term “firearm” shall not include an antique firearm or any device (other than a machinegun or destructive device) which, although designed as a weapon, the Secretary finds by reason of the date of its manufacture, value, design, and other characteristics is primarily a collector’s item and is not likely to be used as a weapon.",
    "The term “machinegun” means any weapon which shoots, is designed to shoot, or can be readily restored to shoot, automatically more than one shot, without manual reloading, by a single function of the trigger. The term shall also include the frame or receiver of any such weapon, any part designed and intended solely and exclusively, or combination of parts designed and intended, for use in converting a weapon into a machinegun, and any combination of parts from which a machinegun can be assembled if such parts are in the possession or under the control of a person.",
    "The term “rifle” means a weapon designed or redesigned, made or remade, and intended to be fired from the shoulder and designed or redesigned and made or remade to use the energy of the explosive in a fixed cartridge to fire only a single projectile through a rifled bore for each single pull of the trigger, and shall include any such weapon which may be readily restored to fire a fixed cartridge.",
    "The term “shotgun” means a weapon designed or redesigned, made or remade, and intended to be fired from the shoulder and designed or redesigned and made or remade to use the energy of the explosive in a fixed shotgun shell to fire through a smooth bore either a number of projectiles (ball shot) or a single projectile for each pull of the trigger, and shall include any such weapon which may be readily restored to fire a fixed shotgun shell.",
    "The term “any other weapon” means any weapon or device capable of being concealed on the person from which a shot can be discharged through the energy of an explosive, a pistol or revolver having a barrel with a smooth bore designed or redesigned to fire a fixed shotgun shell, weapons with combination shotgun and rifle barrels 12 inches or more, less than 18 inches in length, from which only a single discharge can be made from either barrel without manual reloading, and shall include any such weapon which may be readily restored to fire. Such term shall not include a pistol or a revolver having a rifled bore, or rifled bores, or weapons designed, made, or intended to be fired from the shoulder and not capable of firing fixed ammunition.",
    "The term “destructive device” means (1) any explosive, incendiary, or poison gas (A) bomb, (B) grenade, (C) rocket having a propellent charge of more than four ounces, (D) missile having an explosive or incendiary charge of more than one-quarter ounce, (E) mine, or (F) similar device; (2) any type of weapon by whatever name known which will, or which may be readily converted to, expel a projectile by the action of an explosive or other propellant, the barrel or barrels of which have a bore of more than one-half inch in diameter, except a shotgun or shotgun shell which the Secretary finds is generally recognized as particularly suitable for sporting purposes; and (3) any combination of parts either designed or intended for use in converting any device into a destructive device as defined in subparagraphs (1) and (2) and from which a destructive device may be readily assembled. The term “destructive device” shall not include any device which is neither designed nor redesigned for use as a weapon; any device, although originally designed for use as a weapon, which is redesigned for use as a signaling, pyrotechnic, line throwing, safety, or similar device; surplus ordnance sold, loaned, or given by the Secretary of the Army pursuant to the provisions of section 7684(2), 7685, or 7686 of title 10, United States Code; or any other device which the Secretary finds is not likely to be used as a weapon, or is an antique or is a rifle which the owner intends to use solely for sporting purposes.",
    "The term “antique firearm” means any firearm not designed or redesigned for using rim fire or conventional center fire ignition with fixed ammunition and manufactured in or before 1898 (including any matchlock, flintlock, percussion cap, or similar type of ignition system or replica thereof, whether actually manufactured before or after the year 1898) and also any firearm using fixed ammunition manufactured in or before 1898, for which ammunition is no longer manufactured in the United States and is not readily available in the ordinary channels of commercial trade.",
    "The term “unserviceable firearm” means a firearm which is incapable of discharging a shot by means of an explosive and incapable of being readily restored to a firing condition.",
    "The term “make”, and the various derivatives of such word, shall include manufacturing (other than by one qualified to engage in such business under this chapter), putting together, altering, any combination of these, or otherwise producing a firearm.",
    "The term “transfer” and the various derivatives of such word, shall include selling, assigning, pledging, leasing, loaning, giving away, or otherwise disposing of.",
    "The term “dealer” means any person, not a manufacturer or importer, engaged in the business of selling, renting, leasing, or loaning firearms and shall include pawnbrokers who accept firearms as collateral for loans.",
    "The term “importer” means any person who is engaged in the business of importing or bringing firearms into the United States.",
    "The term “manufacturer” means any person who is engaged in the business of manufacturing firearms."]
  -- US:5848
  | .chapter53Evidence =>
    ["No information or evidence obtained from an application, registration, or records required to be submitted or retained by a natural person in order to comply with any provision of this chapter or regulations issued thereunder, shall, except as provided in subsection (b) of this section, be used, directly or indirectly, as evidence against that person in a criminal proceeding with respect to a violation of law occurring prior to or concurrently with the filing of the application or registration, or the compiling of the records containing the information or evidence.",
    "Subsection (a) of this section shall not preclude the use of any such information or evidence in a prosecution or other action under any applicable provision of law with respect to the furnishing of false information."]
  -- US:5851
  | .chapter53BusinessExemption =>
    ["Any person required to pay special (occupational) tax under section 5801 shall be relieved from payment of that tax if he establishes to the satisfaction of the Secretary that his business is conducted exclusively with, or on behalf of, the United States or any department, independent establishment, or agency thereof. The Secretary may relieve any person manufacturing firearms for, or on behalf of, the United States from compliance with any provision of this chapter in the conduct of such business.",
    "The exemption provided for in subsection (a) of this section may be obtained by filing with the Secretary an application on such form and containing such information as may by regulations be prescribed. The exemptions must thereafter be renewed on or before July 1 of each year. Approval of the application by the Secretary shall entitle the applicant to the exemptions stated on the approved application."]
  -- US:5852
  | .chapter53EventExemption =>
    ["Any firearm may be transferred to the United States or any department, independent establishment, or agency thereof, without payment of the transfer tax imposed by section 5811.",
    "Any firearm may be made by, or on behalf of, the United States, or any department, independent establishment, or agency thereof, without payment of the making tax imposed by section 5821.",
    "A manufacturer qualified under this chapter to engage in such business may make the type of firearm which he is qualified to manufacture without payment of the making tax imposed by section 5821.",
    "A firearm registered to a person qualified under this chapter to engage in business as an importer, manufacturer, or dealer may be transferred by that person without payment of the transfer tax imposed by section 5811 to any other person qualified under this chapter to manufacture, import, or deal in that type of firearm.",
    "An unserviceable firearm may be transferred as a curio or ornament without payment of the transfer tax imposed by section 5811, under such requirements as the Secretary may by regulations prescribe.",
    "No firearm may be transferred or made exempt from tax under the provisions of this section unless the transfer or making is performed pursuant to an application in such form and manner as the Secretary may by regulations prescribe."]
  -- US:5853
  | .chapter53LocalAgency =>
    ["A firearm may be transferred without the payment of the transfer tax imposed by section 5811 to any State, possession of the United States, any political subdivision thereof, or any official police organization of such a government entity engaged in criminal investigations.",
    "A firearm may be made without payment of the making tax imposed by section 5821 by, or on behalf of, any State, or possession of the United States, any political subdivision thereof, or any official police organization of such a government entity engaged in criminal investigations.",
    "No firearm may be transferred or made exempt from tax under this section unless the transfer or making is performed pursuant to an application in such form and manner as the Secretary may by regulations prescribe."]
  -- US:5861
  | .chapter53Violation =>
    ["It shall be unlawful for any person—",
    "to engage in business as a manufacturer or importer of, or dealer in, firearms without having paid the special (occupational) tax required by section 5801 for his business or having registered as required by section 5802; or",
    "to receive or possess a firearm transferred to him in violation of the provisions of this chapter; or",
    "to receive or possess a firearm made in violation of the provisions of this chapter; or",
    "to receive or possess a firearm which is not registered to him in the National Firearms Registration and Transfer Record; or",
    "to transfer a firearm in violation of the provisions of this chapter; or",
    "to make a firearm in violation of the provisions of this chapter; or",
    "to obliterate, remove, change, or alter the serial number or other identification of a firearm required by this chapter; or",
    "to receive or possess a firearm having the serial number or other identification required by this chapter obliterated, removed, changed, or altered; or",
    "to receive or possess a firearm which is not identified by a serial number as required by this chapter; or",
    "to transport, deliver, or receive any firearm in interstate commerce which has not been registered as required by this chapter; or",
    "to receive or possess a firearm which has been imported or brought into the United States in violation of section 5844; or",
    "to make, or cause the making of, a false entry on any application, return, or record required by this chapter, knowing such entry to be false."]
  -- US:5872
  | .chapter53Forfeiture =>
    ["Any firearm involved in any violation of the provisions of this chapter shall be subject to seizure and forfeiture, and (except as provided in subsection (b)) all the provisions of internal revenue laws relating to searches, seizures, and forfeitures of unstamped articles are extended to and made to apply to the articles taxed under this chapter, and the persons to whom this chapter applies.",
    "In the case of the forfeiture of any firearm by reason of a violation of this chapter, no notice of public sale shall be required; no such firearm shall be sold at public sale; if such firearm is forfeited for a violation of this chapter and there is no remission or mitigation of forfeiture thereof, it shall be delivered by the Secretary to the Administrator of General Services, General Services Administration, who may order such firearm destroyed or may sell it to any State, or possession, or political subdivision thereof, or at the request of the Secretary, may authorize its retention for official use of the Treasury Department, or may transfer it without charge to any executive department or independent establishment of the Government for use by it."]
  -- US:6694
  | .preparedPosition =>
    ["If a tax return preparer—",
    "prepares any return or claim of refund with respect to which any part of an understatement of liability is due to a position described in paragraph (2), and",
    "knew (or reasonably should have known) of the position,",
    "such tax return preparer shall pay a penalty with respect to each such return or claim in an amount equal to the greater of $1,000 or 50 percent of the income derived (or to be derived) by the tax return preparer with respect to the return or claim.",
    "Except as otherwise provided in this paragraph, a position is described in this paragraph unless there is or was substantial authority for the position.",
    "If the position was disclosed as provided in section 6662(d)(2)(B)(ii)(I) and is not a position to which subparagraph (C) applies, the position is described in this paragraph unless there is a reasonable basis for the position.",
    "If the position is with respect to a tax shelter (as defined in section 6662(d)(2)(C)(ii)) or a reportable transaction to which section 6662A applies, the position is described in this paragraph unless it is reasonable to believe that the position would more likely than not be sustained on its merits.",
    "No penalty shall be imposed under this subsection if it is shown that there is reasonable cause for the understatement and the tax return preparer acted in good faith.",
    "Any tax return preparer who prepares any return or claim for refund with respect to which any part of an understatement of liability is due to a conduct described in paragraph (2) shall pay a penalty with respect to each such return or claim in an amount equal to the greater of—",
    "$5,000, or",
    "75 percent of the income derived (or to be derived) by the tax return preparer with respect to the return or claim.",
    "Conduct described in this paragraph is conduct by the tax return preparer which is—",
    "a willful attempt in any manner to understate the liability for tax on the return or claim, or",
    "a reckless or intentional disregard of rules or regulations.",
    "The amount of any penalty payable by any person by reason of this subsection for any return or claim for refund shall be reduced by the amount of the penalty paid by such person by reason of subsection (a).",
    "If, within 30 days after the day on which notice and demand of any penalty under subsection (a) or (b) is made against any person who is a tax return preparer, such person pays an amount which is not less than 15 percent of the amount of such penalty and files a claim for refund of the amount so paid, no levy or proceeding in court for the collection of the remainder of such penalty shall be made, begun, or prosecuted until the final resolution of a proceeding begun as provided in paragraph (2). Notwithstanding the provisions of section 7421(a), the beginning of such proceeding or levy during the time such prohibition is in force may be enjoined by a proceeding in the proper court. Nothing in this paragraph shall be construed to prohibit any counterclaim for the remainder of such penalty in a proceeding begun as provided in paragraph (2).",
    "If, within 30 days after the day on which his claim for refund of any partial payment of any penalty under subsection (a) or (b) is denied (or, if earlier, within 30 days after the expiration of 6 months after the day on which he filed the claim for refund), the tax return preparer fails to begin a proceeding in the appropriate United States district court for the determination of his liability for such penalty, paragraph (1) shall cease to apply with respect to such penalty, effective on the day following the close of the applicable 30-day period referred to in this paragraph.",
    "The running of the period of limitations provided in section 6502 on the collection by levy or by a proceeding in court in respect of any penalty described in paragraph (1) shall be suspended for the period during which the Secretary is prohibited from collecting by levy or a proceeding in court.",
    "If at any time there is a final administrative determination or a final judicial decision that there was no understatement of liability in the case of any return or claim for refund with respect to which a penalty under subsection (a) or (b) has been assessed, such assessment shall be abated, and if any portion of such penalty has been paid the amount so paid shall be refunded to the person who made such payment as an overpayment of tax without regard to any period of limitations which, but for this subsection, would apply to the making of such refund.",
    "For purposes of this section, the term “understatement of liability” means any understatement of the net amount payable with respect to any tax imposed by this title or any overstatement of the net amount creditable or refundable with respect to any such tax. Except as otherwise provided in subsection (d), the determination of whether or not there is an understatement of liability shall be made without regard to any administrative or judicial action involving the taxpayer.",
    "For definition of tax return preparer, see section 7701(a)(36)."]
  -- US:6695
  | .preparerFailure =>
    ["Any person who is a tax return preparer with respect to any return or claim for refund who fails to comply with section 6107(a) with respect to such return or claim shall pay a penalty of $50 for such failure, unless it is shown that such failure is due to reasonable cause and not due to willful neglect. The maximum penalty imposed under this subsection on any person with respect to documents filed during any calendar year shall not exceed $25,000.",
    "Any person who is a tax return preparer with respect to any return or claim for refund, who is required by regulations prescribed by the Secretary to sign such return or claim, and who fails to comply with such regulations with respect to such return or claim shall pay a penalty of $50 for such failure, unless it is shown that such failure is due to reasonable cause and not due to willful neglect. The maximum penalty imposed under this subsection on any person with respect to documents filed during any calendar year shall not exceed $25,000.",
    "Any person who is a tax return preparer with respect to any return or claim for refund and who fails to comply with section 6109(a)(4) with respect to such return or claim shall pay a penalty of $50 for such failure, unless it is shown that such failure is due to reasonable cause and not due to willful neglect. The maximum penalty imposed under this subsection on any person with respect to documents filed during any calendar year shall not exceed $25,000.",
    "Any person who is a tax return preparer with respect to any return or claim for refund who fails to comply with section 6107(b) with respect to such return or claim shall pay a penalty of $50 for each such failure, unless it is shown that such failure is due to reasonable cause and not due to willful neglect. The maximum penalty imposed under this subsection on any person with respect to any return period shall not exceed $25,000.",
    "Any person required to make a return under section 6060 who fails to comply with the requirements of such section shall pay a penalty of $50 for—",
    "each failure to file a return as required under such section, and",
    "each failure to set forth an item in the return as required under section,",
    "unless it is shown that such failure is due to reasonable cause and not due to willful neglect. The maximum penalty imposed under this subsection on any person with respect to any return period shall not exceed $25,000.",
    "Any person who is a tax return preparer who endorses or otherwise negotiates (directly or through an agent) any check made in respect of the taxes imposed by this title which is issued to a taxpayer (other than the tax return preparer) shall pay a penalty of $500 with respect to each such check. The preceding sentence shall not apply with respect to the deposit by a bank (within the meaning of section 581) of the full amount of the check in the taxpayer’s account in such bank for the benefit of the taxpayer.",
    "Any person who is a tax return preparer with respect to any return or claim for refund who fails to comply with due diligence requirements imposed by the Secretary by regulations with respect to determining—",
    "eligibility to file as a head of household (as defined in section 2(b)) on the return, or",
    "eligibility for, or the amount of, the credit allowable by section 24, 25A(a)(1), or 32,",
    "shall pay a penalty of $500 for each such failure.",
    "In the case of any failure relating to a return or claim for refund filed in a calendar year beginning after 2014, each of the dollar amounts under subsections (a), (b), (c), (d), (e), (f), and (g) shall be increased by an amount equal to such dollar amount multiplied by the cost-of-living adjustment determined under section 1(f)(3) for the calendar year determined by substituting “calendar year 2013” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
    "If any amount adjusted under paragraph (1)—",
    "is not less than $5,000 and is not a multiple of $500, such amount shall be rounded to the next lowest multiple of $500, and",
    "is not described in subparagraph (A) and is not a multiple of $5, such amount shall be rounded to the next lowest multiple of $5."]
  -- US:6696
  | .preparerLimit =>
    ["The penalties provided by sections 6694, 6695, 6695A, and 6695B shall be in addition to any other penalties provided by law.",
    "Subchapter B of chapter 63 (relating to deficiency procedures for income, estate, gift, and certain excise taxes) shall not apply with respect to the assessment or collection of the penalties provided by sections 6694, 6695, 6695A, and 6695B.",
    "Any claim for credit or refund of any penalty paid under section 6694, 6695, 6695A, or 6695B shall be filed in accordance with regulations prescribed by the Secretary.",
    "The amount of any penalty under section 6694(a), 6695, or 6695A shall be assessed within 3 years (or, in the case of any penalty under section 6695B, 6 years) after the return or claim for refund with respect to which the penalty is assessed was filed, and no proceeding in court without assessment for the collection of such tax shall be begun after the expiration of such period. In the case of any penalty under section 6694(b), the penalty may be assessed, or a proceeding in court for the collection of the penalty may be begun without assessment, at any time.",
    "Except as provided in section 6694(d), any claim for refund of an overpayment of any penalty assessed under section 6694, 6695, or 6695A shall be filed within 3 years (or, in the case of any claim for refund of an overpayment of any penalty assessed under section 6695B, 6 years) from the time the penalty was paid.",
    "For purposes of sections 6694, 6695, 6695A, and 6695B—",
    "The term “return” means any return of any tax imposed by this title, any administrative adjustment request under section 6227, and any partnership adjustment tracking report under section 6226(b)(4)(A).",
    "The term “claim for refund” means a claim for refund of, or credit against, any tax imposed by this title."]
  -- US:6700
  | .promotionClaim =>
    ["Any person who—",
    "organizes (or assists in the organization of)—",
    "a partnership or other entity,",
    "any investment plan or arrangement, or",
    "any other plan or arrangement, or",
    "participates (directly or indirectly) in the sale of any interest in an entity or plan or arrangement referred to in subparagraph (A), and",
    "makes or furnishes or causes another person to make or furnish (in connection with such organization or sale)—",
    "a statement with respect to the allowability of any deduction or credit, the excludability of any income, or the securing of any other tax benefit by reason of holding an interest in the entity or participating in the plan or arrangement which the person knows or has reason to know is false or fraudulent as to any material matter, or",
    "a gross valuation overstatement as to any material matter,",
    "shall pay, with respect to each activity described in paragraph (1), a penalty equal to $1,000 or, if the person establishes that it is lesser, 100 percent of the gross income derived (or to be derived) by such person from such activity. For purposes of the preceding sentence, activities described in paragraph (1)(A) with respect to each entity or arrangement shall be treated as a separate activity and participation in each sale described in paragraph (1)(B) shall be so treated. Notwithstanding the first sentence, if an activity with respect to which a penalty imposed under this subsection involves a statement described in paragraph (2)(A), the amount of the penalty shall be equal to 50 percent of the gross income derived (or to be derived) from such activity by the person on which the penalty is imposed.",
    "For purposes of this section, the term “gross valuation overstatement” means any statement as to the value of any property or services if—",
    "the value so stated exceeds 200 percent of the amount determined to be the correct valuation, and",
    "the value of such property or services is directly related to the amount of any deduction or credit allowable under chapter 1 to any participant.",
    "The Secretary may waive all or any part of the penalty provided by subsection (a) with respect to any gross valuation overstatement on a showing that there was a reasonable basis for the valuation and that such valuation was made in good faith.",
    "The penalty imposed by this section shall be in addition to any other penalty provided by law."]
  -- US:6701
  | .aidedReturn =>
    ["Any person—",
    "who aids or assists in, procures, or advises with respect to, the preparation or presentation of any portion of a return, affidavit, claim, or other document,",
    "who knows (or has reason to believe) that such portion will be used in connection with any material matter arising under the internal revenue laws, and",
    "who knows that such portion (if so used) would result in an understatement of the liability for tax of another person,",
    "shall pay a penalty with respect to each such document in the amount determined under subsection (b).",
    "Except as provided in paragraph (2), the amount of the penalty imposed by subsection (a) shall be $1,000.",
    "If the return, affidavit, claim, or other document relates to the tax liability of a corporation, the amount of the penalty imposed by subsection (a) shall be $10,000.",
    "If any person is subject to a penalty under subsection (a) with respect to any document relating to any taxpayer for any taxable period (or where there is no taxable period, any taxable event), such person shall not be subject to a penalty under subsection (a) with respect to any other document relating to such taxpayer for such taxable period (or event).",
    "For purposes of subsection (a), the term “procures” includes—",
    "ordering (or otherwise causing) a subordinate to do an act, and",
    "knowing of, and not attempting to prevent, participation by a subordinate in an act.",
    "For purposes of paragraph (1), the term “subordinate” means any other person (whether or not a director, officer, employee, or agent of the taxpayer involved) over whose activities the person has direction, supervision, or control.",
    "Subsection (a) shall apply whether or not the understatement is with the knowledge or consent of the persons authorized or required to present the return, affidavit, claim, or other document.",
    "For purposes of subsection (a)(1), a person furnishing typing, reproducing, or other mechanical assistance with respect to a document shall not be treated as having aided or assisted in the preparation of such document by reason of such assistance.",
    "Except as provided by paragraphs (2) and (3), the penalty imposed by this section shall be in addition to any other penalty provided by law.",
    "No penalty shall be assessed under subsection (a) or (b) of section 6694 on any person with respect to any document for which a penalty is assessed on such person under subsection (a).",
    "No penalty shall be assessed under section 6700 on any person with respect to any document for which a penalty is assessed on such person under subsection (a)."]
  -- US:6702
  | .unfoundedReturn =>
    ["A person shall pay a penalty of $5,000 if—",
    "such person files what purports to be a return of a tax imposed by this title but which—",
    "does not contain information on which the substantial correctness of the self-assessment may be judged, or",
    "contains information that on its face indicates that the self-assessment is substantially incorrect, and",
    "the conduct referred to in paragraph (1)—",
    "is based on a position which the Secretary has identified as frivolous under subsection (c), or",
    "reflects a desire to delay or impede the administration of Federal tax laws.",
    "Except as provided in paragraph (3), any person who submits a specified frivolous submission shall pay a penalty of $5,000.",
    "For purposes of this section—",
    "The term “specified frivolous submission” means a specified submission if any portion of such submission—",
    "is based on a position which the Secretary has identified as frivolous under subsection (c), or",
    "reflects a desire to delay or impede the administration of Federal tax laws.",
    "The term “specified submission” means—",
    "a request for a hearing under—",
    "section 6320 (relating to notice and opportunity for hearing upon filing of notice of lien), or",
    "section 6330 (relating to notice and opportunity for hearing before levy), and",
    "an application under—",
    "section 6159 (relating to agreements for payment of tax liability in installments),",
    "section 7122 (relating to compromises), or",
    "section 7811 (relating to taxpayer assistance orders).",
    "If the Secretary provides a person with notice that a submission is a specified frivolous submission and such person withdraws such submission within 30 days after such notice, the penalty imposed under paragraph (1) shall not apply with respect to such submission.",
    "The Secretary shall prescribe (and periodically revise) a list of positions which the Secretary has identified as being frivolous for purposes of this subsection. The Secretary shall not include in such list any position that the Secretary determines meets the requirement of section 6662(d)(2)(B)(ii)(II).",
    "The Secretary may reduce the amount of any penalty imposed under this section if the Secretary determines that such reduction would promote compliance with and administration of the Federal tax laws.",
    "The penalties imposed by this section shall be in addition to any other penalty provided by law.",
    "An administrative adjustment request under section 6227 and a partnership adjustment tracking report under section 6226(b)(4)(A) shall be treated as a return for purposes of this section."]
  -- US:6703
  | .promoterSuit =>
    ["In any proceeding involving the issue of whether or not any person is liable for a penalty under section 6700, 6701, or 6702, the burden of proof with respect to such issue shall be on the Secretary.",
    "Subchapter B of chapter 63 (relating to deficiency procedures) shall not apply with respect to the assessment or collection of the penalties provided by sections 6700, 6701, and 6702.",
    "If, within 30 days after the day on which notice and demand of any penalty under section 6700 or 6701 is made against any person, such person pays an amount which is not less than 15 percent of the amount of such penalty and files a claim for refund of the amount so paid, no levy or proceeding in court for the collection of the remainder of such penalty shall be made, begun, or prosecuted until the final resolution of a proceeding begun as provided in paragraph (2). Notwithstanding the provisions of section 7421(a), the beginning of such proceeding or levy during the time such prohibition is in force may be enjoined by a proceeding in the proper court. Nothing in this paragraph shall be construed to prohibit any counterclaim for the remainder of such penalty in a proceeding begun as provided in paragraph (2).",
    "If, within 30 days after the day on which his claim for refund of any partial payment of any penalty under section 6700 or 6701 is denied (or, if earlier, within 30 days after the expiration of 6 months after the day on which he filed the claim for refund), the person fails to begin a proceeding in the appropriate United States district court for the determination of his liability for such penalty, paragraph (1) shall cease to apply with respect to such penalty, effective on the day following the close of the applicable 30-day period referred to in this paragraph.",
    "The running of the period of limitations provided in section 6502 on the collection by levy or by a proceeding in court in respect of any penalty described in paragraph (1) shall be suspended for the period during which the Secretary is prohibited from collecting by levy or a proceeding in court."]
  -- US:6713
  | .preparerDisclosure =>
    ["If any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns of tax imposed by chapter 1, or any person who for compensation prepares any such return for any other person, and who—",
    "discloses any information furnished to him for, or in connection with, the preparation of any such return, or",
    "uses any such information for any purpose other than to prepare, or assist in preparing, any such return,",
    "shall pay a penalty of $250 for each such disclosure or use, but the total amount imposed under this subsection on such a person for any calendar year shall not exceed $10,000.",
    "In the case of a disclosure or use described in subsection (a) that is made in connection with a crime relating to the misappropriation of another person’s taxpayer identity (as defined in section 6103(b)(6)), whether or not such crime involves any tax filing, subsection (a) shall be applied—",
    "by substituting “$1,000” for “$250”, and",
    "by substituting “$50,000” for “$10,000”.",
    "The limitation on the total amount of the penalty under subsection (a) shall be applied separately with respect to disclosures or uses to which this subsection applies and to which it does not apply.",
    "The rules of section 7216(b) shall apply for purposes of this section.",
    "Subchapter B of chapter 63 (relating to deficiency procedures for income, estate, gift, and certain excise taxes) shall not apply in respect of the assessment or collection of any penalty imposed by this section."]
  -- US:6751
  | .assessmentConsent =>
    ["The Secretary shall include with each notice of penalty under this title information with respect to the name of the penalty, the section of this title under which the penalty is imposed, and a computation of the penalty.",
    "No penalty under this title shall be assessed unless the initial determination of such assessment is personally approved (in writing) by the immediate supervisor of the individual making such determination or such higher level official as the Secretary may designate.",
    "Paragraph (1) shall not apply to—",
    "any addition to tax under section 6651, 6654, 6655, or 6662 (but only with respect to an addition to tax by reason of paragraph (9) or (10) of subsection (b) thereof); or",
    "any other penalty automatically calculated through electronic means.",
    "For purposes of this section, the term “penalty” includes any addition to tax or any additional amount."]
  -- US:6695A
  | .errantAppraisal =>
    ["If—",
    "a person prepares an appraisal of the value of property and such person knows, or reasonably should have known, that the appraisal would be used in connection with a return or a claim for refund, and",
    "the claimed value of the property on a return or claim for refund which is based on such appraisal results in a substantial valuation misstatement under chapter 1 (within the meaning of section 6662(e)), a substantial estate or gift tax valuation understatement (within the meaning of section 6662(g)), or a gross valuation misstatement (within the meaning of section 6662(h)), with respect to such property,",
    "then such person shall pay a penalty in the amount determined under subsection (b).",
    "The amount of the penalty imposed under subsection (a) on any person with respect to an appraisal shall be equal to the lesser of—",
    "the greater of—",
    "10 percent of the amount of the underpayment (as defined in section 6664(a)) attributable to the misstatement described in subsection (a)(2), or",
    "$1,000, or",
    "125 percent of the gross income received by the person described in subsection (a)(1) from the preparation of the appraisal.",
    "No penalty shall be imposed under subsection (a) if the person establishes to the satisfaction of the Secretary that the value established in the appraisal was more likely than not the proper value."]
  -- US:6695B
  | .energyCertification =>
    ["If—",
    "a person—",
    "provides a certification described in clause (iii)(II)(bb) of section 7701(a)(52)(D) with respect to any manufactured product, eligible component, or constituent element, material, or subcomponent of an eligible component, and",
    "knows, or reasonably should have known, that the certification would be used in connection with a determination under such section,",
    "such person knows, or reasonably should have known, that such certification is inaccurate or false with respect to—",
    "whether such property was produced or manufactured by a prohibited foreign entity, or",
    "the total direct costs or total direct material costs of such property that was not produced or manufactured by a prohibited foreign entity that were provided on such certification, and",
    "the inaccuracy or falsity described in paragraph (2) resulted in the disallowance of an applicable energy credit (as defined in section 6662(m)(2)) and an understatement of income tax (within the meaning of section 6662(d)(2)) for the taxable year in an amount which exceeds the lesser of—",
    "5 percent of the tax required to be shown on the return for the taxable year, or",
    "$100,000,",
    "then such person shall pay a penalty in the amount determined under subsection (b).",
    "The amount of the penalty imposed under subsection (a) on any person with respect to a certification shall be equal to the greater of—",
    "10 percent of the amount of the underpayment (as defined in section 6664(a)) solely attributable to the inaccuracy or falsity described in subsection (a)(2), or",
    "$5,000.",
    "No penalty shall be imposed under subsection (a) if the person establishes to the satisfaction of the Secretary that any inaccuracy or falsity described in subsection (a)(2) is due to a reasonable cause and not willful neglect.",
    "Any term used in this section which is also used in section 7701(a)(52) shall have the meaning given such term in such section."]
  -- US:6653
  | .stampCharge =>
    ["Any person (as defined in section 6671(b)) who—",
    "willfully fails to pay any tax imposed by this title which is payable by stamp, coupons, tickets, books, or other devices or methods prescribed by this title or by regulations under the authority of this title, or",
    "willfully attempts in any manner to evade or defeat any such tax or the payment thereof,",
    "shall, in addition to other penalties provided by law, be liable for a penalty of 50 percent of the total amount of the underpayment of the tax."]
  -- US:6658
  | .insolventPenalty =>
    ["No addition to the tax shall be made under section 6651, 6654, or 6655 for failure to make timely payment of tax with respect to a period during which a case is pending under title 11 of the United States Code—",
    "if such tax was incurred by the estate and the failure occurred pursuant to an order of the court finding probable insufficiency of funds of the estate to pay administrative expenses, or",
    "if—",
    "such tax was incurred by the debtor before the earlier of the order for relief or (in the involuntary case) the appointment of a trustee, and",
    "the petition was filed before the due date prescribed by law (including extensions) for filing a return of such tax, or",
    "the date for making the addition to the tax occurs on or after the day on which the petition was filed.",
    "Subsection (a) shall not apply to any liability for an addition to the tax which arises from the failure to pay or deposit a tax withheld or collected from others and required to be paid to the United States."]
  -- US:6659
  | .invalidChildElection =>
    ["In the case of any individual who makes an election under section 6434 with respect to an individual who is not an eligible child of the taxpayer—",
    "if such election was made due to negligence or disregard of the rules or regulations, there shall be imposed a penalty of $500, or",
    "if such election was made due to fraud, there shall be imposed a penalty of $1,000.",
    "The term “eligible child” has the meaning given such term under section 6434.",
    "The terms “negligence” and “disregard” have the same meaning as when such terms are used in section 6662."]
  -- US:6671
  | .assessableCivil =>
    ["The penalties and liabilities provided by this subchapter shall be paid upon notice and demand by the Secretary, and shall be assessed and collected in the same manner as taxes. Except as otherwise provided, any reference in this title to “tax” imposed by this title shall be deemed also to refer to the penalties and liabilities provided by this subchapter.",
    "The term “person”, as used in this subchapter, includes an officer or employee of a corporation, or a member or employee of a partnership, who as such officer, employee, or member is under a duty to perform the act in respect of which the violation occurs."]
  -- US:6673
  | .civilCourtCharge =>
    ["Whenever it appears to the Tax Court that—",
    "proceedings before it have been instituted or maintained by the taxpayer primarily for delay,",
    "the taxpayer’s position in such proceeding is frivolous or groundless, or",
    "the taxpayer unreasonably failed to pursue available administrative remedies,",
    "the Tax Court, in its decision, may require the taxpayer to pay to the United States a penalty not in excess of $25,000.",
    "Whenever it appears to the Tax Court that any attorney or other person admitted to practice before the Tax Court has multiplied the proceedings in any case unreasonably and vexatiously, the Tax Court may require—",
    "that such attorney or other person pay personally the excess costs, expenses, and attorneys’ fees reasonably incurred because of such conduct, or",
    "if such attorney is appearing on behalf of the Commissioner of Internal Revenue, that the United States pay such excess costs, expenses, and attorneys’ fees in the same manner as such an award by a district court.",
    "Whenever it appears to the court that the taxpayer’s position in the proceedings before the court instituted or maintained by such taxpayer under section 7433 is frivolous or groundless, the court may require the taxpayer to pay to the United States a penalty not in excess of $10,000.",
    "In any civil proceeding before any court (other than the Tax Court) which is brought by or against the United States in connection with the determination, collection, or refund of any tax, interest, or penalty under this title, any monetary sanctions, penalties, or costs awarded by the court to the United States may be assessed by the Secretary and, upon notice and demand, may be collected in the same manner as a tax.",
    "In connection with any appeal from a proceeding in the Tax Court or a civil proceeding described in paragraph (2), an order of a United States Court of Appeals or the Supreme Court awarding monetary sanctions, penalties or court costs to the United States may be registered in a district court upon filing a certified copy of such order and shall be enforceable as other district court judgments. Any such sanctions, penalties, or costs may be assessed by the Secretary and, upon notice and demand, may be collected in the same manner as a tax."]
  -- US:6676
  | .incorrectRefund =>
    ["If a claim for refund or credit with respect to income or employment tax is made for an excessive amount, unless it is shown that the claim for such excessive amount is due to reasonable cause, the person making such claim shall be liable for a penalty in an amount equal to 20 percent of the excessive amount.",
    "For purposes of this section, the term “excessive amount” means in the case of any person the amount by which the amount of the claim for refund or credit for any taxable year exceeds the amount of such claim allowable under this title for such taxable year.",
    "For purposes of this section, any excessive amount which is attributable to any transaction described in section 6662(b)(6) shall not be treated as due to reasonable cause.",
    "This section shall not apply to any portion of the excessive amount of a claim for refund or credit which is subject to a penalty imposed under part II of subchapter A of chapter 68."]
  -- US:6677
  | .foreignTrustPenalty =>
    ["In addition to any criminal penalty provided by law, if any notice or return required to be filed by section 6048—",
    "is not filed on or before the time provided in such section, or",
    "does not include all the information required pursuant to such section or includes incorrect information,",
    "the person required to file such notice or return shall pay a penalty equal to the greater of $10,000 or 35 percent of the gross reportable amount. If any failure described in the preceding sentence continues for more than 90 days after the day on which the Secretary mails notice of such failure to the person required to pay such penalty, such person shall pay a penalty (in addition to the amount determined under the preceding sentence) of $10,000 for each 30-day period (or fraction thereof) during which such failure continues after the expiration of such 90-day period. At such time as the gross reportable amount with respect to any failure can be determined by the Secretary, any subsequent penalty imposed under this subsection with respect to such failure shall be reduced as necessary to assure that the aggregate amount of such penalties do not exceed the gross reportable amount (and to the extent that such aggregate amount already exceeds the gross reportable amount the Secretary shall refund such excess to the taxpayer).",
    "In the case of a return required under section 6048(b)—",
    "the United States person referred to in such section shall be liable for the penalty imposed by subsection (a), and",
    "subsection (a) shall be applied by substituting “5 percent” for “35 percent”.",
    "For purposes of subsection (a), the term “gross reportable amount” means—",
    "the gross value of the property involved in the event (determined as of the date of the event) in the case of a failure relating to section 6048(a),",
    "the gross value of the portion of the trust’s assets at the close of the year treated as owned by the United States person in the case of a failure relating to section 6048(b)(1), and",
    "the gross amount of the distributions in the case of a failure relating to section 6048(c).",
    "No penalty shall be imposed by this section on any failure which is shown to be due to reasonable cause and not due to willful neglect. The fact that a foreign jurisdiction would impose a civil or criminal penalty on the taxpayer (or any other person) for disclosing the required information is not reasonable cause.",
    "Subchapter B of chapter 63 (relating to deficiency procedures for income, estate, gift, and certain excise taxes) shall not apply in respect of the assessment or collection of any penalty imposed by subsection (a)."]
  -- US:6679
  | .foreignExchangeFailure =>
    ["In addition to any criminal penalty provided by law, any person required to file a return under section 6046 or 6046A who fails to file such return at the time provided in such section, or who files a return which does not show the information required pursuant to such section, shall pay a penalty of $10,000, unless it is shown that such failure is due to reasonable cause.",
    "If any failure described in paragraph (1) continues for more than 90 days after the day on which the Secretary mails notice of such failure to the United States person, such person shall pay a penalty (in addition to the amount required under paragraph (1)) of $10,000 for each 30-day period (or fraction thereof) during which such failure continues after the expiration of such 90-day period. The increase in any penalty under this paragraph shall not exceed $50,000.",
    "Subchapter B of chapter 63 (relating to deficiency procedure for income, estate, gift, and certain excise taxes) shall not apply in respect of the assessment or collection of any penalty imposed by subsection (a)."]
  -- US:6682
  | .unsupportedCertificate =>
    ["In addition to any criminal penalty provided by law, if—",
    "any individual makes a statement under section 3402 or section 3406 which results in a decrease in the amounts deducted and withheld under chapter 24, and",
    "as of the time such statement was made, there was no reasonable basis for such statement,",
    "such individual shall pay a penalty of $500 for such statement.",
    "The Secretary may waive (in whole or in part) the penalty imposed under subsection (a) if the taxes imposed with respect to the individual under subtitle A for the taxable year are equal to or less than the sum of—",
    "the credits against such taxes allowed by part IV of subchapter A of chapter 1, and",
    "the payments of estimated tax which are considered payments on account of such taxes.",
    "Subchapter B of chapter 63 (relating to deficiency procedures for income, estate, gift, and certain excise taxes) shall not apply in respect to the assessment or collection of any penalty imposed by subsection (a)."]
  -- US:6684
  | .foundationRepeat =>
    ["If any person becomes liable for tax under any section of chapter 42 (relating to private foundations and certain other tax-exempt organizations) by reason of any act or failure to act which is not due to reasonable cause and either—",
    "such person has theretofore been liable for tax under such chapter, or",
    "such act or failure to act is both willful and flagrant,",
    "then such person shall be liable for a penalty equal to the amount of such tax."]
  -- US:6689
  | .foreignCreditChange =>
    ["If the taxpayer fails to notify the Secretary (on or before the date prescribed by regulations for giving such notice) of a foreign tax redetermination, unless it is shown that such failure is due to reasonable cause and not due to willful neglect, there shall be added to the deficiency attributable to such redetermination an amount (not in excess of 25 percent of the deficiency) determined as follows—",
    "5 percent of the deficiency if the failure is for not more than 1 month, with",
    "an additional 5 percent of the deficiency for each month (or fraction thereof) during which the failure continues.",
    "For purposes of this section, the term “foreign tax redetermination” means any redetermination for which a notice is required under subsection (c) of section 905 or paragraph (2) of section 404A(g)."]
  -- US:6693
  | .taxFavoredReports =>
    ["If a person required to file a report under a provision referred to in paragraph (2) fails to file such report at the time and in the manner required by such provision, such person shall pay a penalty of $50 for each failure unless it is shown that such failure is due to reasonable cause.",
    "The provisions referred to in this paragraph are—",
    "subsections (i) and ( l ) of section 408 (relating to individual retirement plans),",
    "section 220(h) (relating to Archer MSAs),",
    "section 223(h) (relating to health savings accounts),",
    "section 529(d) (relating to qualified tuition programs),",
    "section 529A(d) (relating to qualified ABLE programs),",
    "section 530(h) (relating to Coverdell education savings accounts), and",
    "section 530A(i) (relating to Trump accounts).",
    "This subsection shall not apply to any report which is an information return described in section 6724(d)(1)(C)(i) or a payee statement described in section 6724(d)(2)(X).",
    "Any individual who—",
    "is required to furnish information under section 408( o )(4) as to the amount of designated nondeductible contributions made for any taxable year, and",
    "overstates the amount of such contributions made for such taxable year,",
    "shall pay a penalty of $100 for each such overstatement unless it is shown that such overstatement is due to reasonable cause.",
    "Any individual who fails to file a form required to be filed by the Secretary under section 408( o )(4) shall pay a penalty of $50 for each such failure unless it is shown that such failure is due to reasonable cause.",
    "An employer who fails to provide 1 or more notices required by section 408( l )(2)(C) shall pay a penalty of $50 for each day on which such failures continue.",
    "A trustee or issuer who fails—",
    "to provide 1 or more statements required by the last sentence of section 408(i) shall pay a penalty of $50 for each day on which such failures continue, or",
    "to provide 1 or more summary descriptions required by section 408( l )(2)(B) shall pay a penalty of $50 for each day on which such failures continue.",
    "No penalty shall be imposed under this subsection with respect to any failure which the taxpayer shows was due to reasonable cause.",
    "Subchapter B of chapter 63 (relating to deficiency procedures for income, estate, gift, and certain excise taxes) does not apply to the assessment or collection of any penalty imposed by this section."]
  -- US:6704
  | .planRecordCharge =>
    ["Any person who—",
    "has a duty to report or may have a duty to report any information under section 6047(d), and",
    "fails to keep such records as may be required by regulations prescribed under section 6047(d) for the purpose of providing the necessary data base for either current reporting or future reporting,",
    "shall pay a penalty for each calendar year for which there is any failure to keep such records.",
    "The penalty of any person for any calendar year shall be $50, multiplied by the number of individuals with respect to whom such failure occurs in such year.",
    "The penalty under this section of any person for any calendar year shall not exceed $50,000.",
    "No penalty shall be imposed by this section on any person for any failure which is shown to be due to reasonable cause and not to willful neglect.",
    "No penalty shall be imposed by this section on any failure by a person if such failure is attributable to a prior failure which has been penalized under this section and with respect to which the person has made all reasonable efforts to correct the failure.",
    "No penalty shall be imposed by this section on any person for any failure which is attributable to a failure occurring before January 1, 1983 , if the person has made all reasonable efforts to correct such pre-1983 failure."]
  -- US:6705
  | .brokerStatementCharge =>
    ["Any person required under section 3406(d)(2)(B) to provide notice to any payor who willfully fails to provide such notice to such payor shall pay a penalty of $500 for each such failure.",
    "Any penalty imposed by this section shall be in addition to any other penalty provided by law."]
  -- US:6706
  | .oidReportingCharge =>
    ["In the case of a failure to set forth on a debt instrument the information required to be set forth on such instrument under section 1275(c)(1), unless it is shown that such failure is due to reasonable cause and not to willful neglect, the issuer shall pay a penalty of $50 for each instrument with respect to which such a failure exists.",
    "Any issuer who fails to furnish information required under section 1275(c)(2) with respect to any issue of debt instruments on the date prescribed therefor (determined with regard to any extension of time for filing) shall pay a penalty equal to 1 percent of the aggregate issue price of such issue, unless it is shown that such failure is due to reasonable cause and not willful neglect. The amount of the penalty imposed under the preceding sentence with respect to any issue of debt instruments shall not exceed $50,000 for such issue.",
    "Subchapter B of chapter 63 (relating to deficiency procedures for income, estate, gift, and certain excise taxes) shall not apply in respect of the assessment or collection of any penalty imposed by this section."]
  -- US:6710
  | .politicalRequestCharge =>
    ["If there is a failure to meet the requirement of section 6113 with respect to a fundraising solicitation by (or on behalf of) an organization to which section 6113 applies, such organization shall pay a penalty of $1,000 for each day on which such a failure occurred. The maximum penalty imposed under this subsection on failures by any organization during any calendar year shall not exceed $10,000.",
    "No penalty shall be imposed under this section with respect to any failure if it is shown that such failure is due to reasonable cause.",
    "If any failure to which subsection (a) applies is due to intentional disregard of the requirement of section 6113—",
    "the penalty under subsection (a) for the day on which such failure occurred shall be the greater of—",
    "$1,000, or",
    "50 percent of the aggregate cost of the solicitations which occurred on such day and with respect to which there was such a failure,",
    "the $10,000 limitation of subsection (a) shall not apply to any penalty under subsection (a) for the day on which such failure occurred, and",
    "such penalty shall not be taken into account in applying such limitation to other penalties under subsection (a).",
    "For purposes of this section, any failure to meet the requirement of section 6113 with respect to a solicitation—",
    "by television or radio, shall be treated as occurring when the solicitation was telecast or broadcast,",
    "by mail, shall be treated as occurring when the solicitation was mailed,",
    "not by mail but in written or printed form, shall be treated as occurring when the solicitation was distributed, or",
    "by telephone, shall be treated as occurring when the solicitation was made."]
  -- US:6711
  | .governmentServiceOffer =>
    ["If—",
    "a tax-exempt organization offers to sell (or solicits money for) specific information or a routine service for any individual which could be readily obtained by such individual free of charge (or for a nominal charge) from an agency of the Federal Government,",
    "the tax-exempt organization, when making such offer or solicitation, fails to make an express statement (in a conspicuous and easily recognizable format) that the information or service can be so obtained, and",
    "such failure is due to intentional disregard of the requirements of this subsection,",
    "such organization shall pay a penalty determined under subsection (b) for each day on which such a failure occurred.",
    "The penalty under subsection (a) for any day on which a failure referred to in such subsection occurred shall be the greater of—",
    "$1,000, or",
    "50 percent of the aggregate cost of the offers and solicitations referred to in subsection (a)(1) which occurred on such day and with respect to which there was such a failure.",
    "For purposes of this section—",
    "The term “tax-exempt organization” means any organization which—",
    "is described in subsection (c) or (d) of section 501 and exempt from taxation under section 501(a), or",
    "is a political organization (as defined in section 527(e)).",
    "The day on which any failure referred to in subsection (a) occurs shall be determined under rules similar to the rules of section 6710(d)."]
  -- US:6712
  | .undisclosedTreaty =>
    ["If a taxpayer fails to meet the requirements of section 6114, there is hereby imposed a penalty equal to $1,000 ($10,000 in the case of a C corporation) on each such failure.",
    "The Secretary may waive all or any part of the penalty provided by this section on a showing by the taxpayer that there was reasonable cause for the failure and that the taxpayer acted in good faith.",
    "The penalty imposed by this section shall be in addition to any other penalty imposed by law."]
  -- US:6714
  | .contributionNoticePenalty =>
    ["If an organization fails to meet the disclosure requirement of section 6115 with respect to a quid pro quo contribution, such organization shall pay a penalty of $10 for each contribution in respect of which the organization fails to make the required disclosure, except that the total penalty imposed by this subsection with respect to a particular fundraising event or mailing shall not exceed $5,000.",
    "No penalty shall be imposed under this section with respect to any failure if it is shown that such failure is due to reasonable cause."]
  -- US:6720
  | .donatedVehicleStatement =>
    ["Any donee organization required under section 170(f)(12)(A) to furnish a contemporaneous written acknowledgment to a donor which knowingly furnishes a false or fraudulent acknowledgment, or which knowingly fails to furnish such acknowledgment in the manner, at the time, and showing the information required under section 170(f)(12), or regulations prescribed thereunder, shall for each such act, or for each such failure, be subject to a penalty equal to—",
    "in the case of an acknowledgment with respect to a qualified vehicle to which section 170(f)(12)(A)(ii) applies, the greater of—",
    "the product of the highest rate of tax specified in section 1 and the sales price stated on the acknowledgment, or",
    "the gross proceeds from the sale of such vehicle, and",
    "in the case of an acknowledgment with respect to any other qualified vehicle to which section 170(f)(12) applies, the greater of—",
    "the product of the highest rate of tax specified in section 1 and the claimed value of the vehicle, or",
    "$5,000."]
  -- US:6720C
  | .assistanceNoticeFailure =>
    ["Except in the case of a failure described in subsection (b) or (c), any person required to notify a group health plan under section 9501(a)(2)(B) of the American Rescue Plan Act of 2021 who fails to make such a notification at such time and in such manner as the Secretary of Labor may require shall pay a penalty of $250 for each such failure.",
    "In the case of any such failure that is fraudulent, such person shall pay a penalty equal to the greater of—",
    "$250, or",
    "110 percent of the premium assistance provided under section 9501(a)(1)(A) of the American Rescue Plan Act of 2021 after termination of eligibility under such section.",
    "No penalty shall be imposed under this section with respect to any failure if it is shown that such failure is due to reasonable cause and not to willful neglect."]
  -- US:6721
  | .incorrectAgencyReturn =>
    ["In the case of a failure described in paragraph (2) by any person with respect to an information return, such person shall pay a penalty of $250 for each return with respect to which such a failure occurs, but the total amount imposed on such person for all such failures during any calendar year shall not exceed $3,000,000.",
    "For purposes of paragraph (1), the failures described in this paragraph are—",
    "any failure to file an information return with the Secretary on or before the required filing date, and",
    "any failure to include all of the information required to be shown on the return or the inclusion of incorrect information.",
    "If any failure described in subsection (a)(2) is corrected on or before the day 30 days after the required filing date—",
    "the penalty imposed by subsection (a) shall be $50 in lieu of $250, and",
    "the total amount imposed on the person for all such failures during any calendar year which are so corrected shall not exceed $500,000.",
    "If any failure described in subsection (a)(2) is corrected after the 30th day referred to in paragraph (1) but on or before August 1 of the calendar year in which the required filing date occurs—",
    "the penalty imposed by subsection (a) shall be $100 in lieu of $250, and",
    "the total amount imposed on the person for all such failures during the calendar year which are so corrected shall not exceed $1,500,000.",
    "If—",
    "an information return is filed with the Secretary,",
    "there is a failure described in subsection (a)(2)(B) (determined after the application of section 6724(a)) with respect to such return, and",
    "such failure is corrected on or before August 1 of the calendar year in which the required filing date occurs,",
    "for purposes of this section, such return shall be treated as having been filed with all of the correct required information.",
    "The number of information returns to which paragraph (1) applies for any calendar year shall not exceed the greater of—",
    "10, or",
    "one-half of 1 percent of the total number of information returns required to be filed by the person during the calendar year.",
    "If, with respect to an information return filed with the Secretary—",
    "there are 1 or more failures described in subsection (a)(2)(B) relating to an incorrect dollar amount,",
    "no single amount in error differs from the correct amount by more than $100, and",
    "no single amount reported for tax withheld on the information return differs from the correct amount by more than $25,",
    "then no correction shall be required and, for purposes of this section, such return shall be treated as having been filed with all of the correct required information.",
    "Subparagraph (A) shall not apply with respect to any incorrect dollar amount to the extent that such error relates to an amount with respect to which an election is made under section 6722(c)(3)(B).",
    "The Secretary may issue regulations to prevent the abuse of the safe harbor under this paragraph, including regulations providing that this paragraph shall not apply to the extent necessary to prevent any such abuse.",
    "If any person meets the gross receipts test of paragraph (2) with respect to any calendar year, with respect to failures during such calendar year—",
    "subsection (a)(1) shall be applied by substituting “$1,000,000” for “$3,000,000”,",
    "subsection (b)(1)(B) shall be applied by substituting “$175,000” for “$500,000”, and",
    "subsection (b)(2)(B) shall be applied by substituting “$500,000” for “$1,500,000”.",
    "A person meets the gross receipts test of this paragraph for any calendar year if the average annual gross receipts of such person for the most recent 3 taxable years ending before such calendar year do not exceed $5,000,000.",
    "For purposes of subparagraph (A), the rules of paragraphs (2) and (3) of section 448(c) shall apply.",
    "If 1 or more failures described in subsection (a)(2) are due to intentional disregard of the filing requirement (or the correct information reporting requirement), then, with respect to each such failure—",
    "subsections (b), (c), and (d) shall not apply,",
    "the penalty imposed under subsection (a) shall be $500, or, if greater—",
    "in the case of a return other than a return required under section 6045(a), 6041A(b), 6050H, 6050I, 6050J, 6050K, or 6050L, 10 percent of the aggregate amount of the items required to be reported correctly,",
    "in the case of a return required to be filed by section 6045(a), 6050K, or 6050L, 5 percent of the aggregate amount of the items required to be reported correctly,",
    "in the case of a return required to be filed under section 6050I(a) with respect to any transaction (or related transactions), the greater of—",
    "$25,000, or",
    "the amount of cash (within the meaning of section 6050I(d)) received in such transaction (or related transactions) to the extent the amount of such cash does not exceed $100,000, or",
    "in the case of a return required to be filed under section 6050V, 10 percent of the value of the benefit of any contract with respect to which information is required to be included on the return, and",
    "in the case of any penalty determined under paragraph (2)—",
    "the $3,000,000 limitation under subsection (a) shall not apply, and",
    "such penalty shall not be taken into account in applying such limitation (or any similar limitation under subsection (b)) to penalties not determined under paragraph (2).",
    "In the case of any failure relating to a return required to be filed in a calendar year beginning after 2014, each of the dollar amounts under subsections (a), (b), (d) (other than paragraph (2)(A) thereof), and (e) shall be increased by an amount equal to such dollar amount multiplied by the cost-of-living adjustment determined under section 1(f)(3) for the calendar year determined by substituting “calendar year 2011” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
    "If any amount adjusted under paragraph (1)—",
    "is not less than $75,000 and is not a multiple of $500, such amount shall be rounded to the next lowest multiple of $500, and",
    "is not described in subparagraph (A) and is not a multiple of $10, such amount shall be rounded to the next lowest multiple of $10."]
  -- US:6722
  | .incorrectStatement =>
    ["In the case of each failure described in paragraph (2) by any person with respect to a payee statement, such person shall pay a penalty of $250 for each statement with respect to which such a failure occurs, but the total amount imposed on such person for all such failures during any calendar year shall not exceed $3,000,000.",
    "For purposes of paragraph (1), the failures described in this paragraph are—",
    "any failure to furnish a payee statement on or before the date prescribed therefor to the person to whom such statement is required to be furnished, and",
    "any failure to include all of the information required to be shown on a payee statement or the inclusion of incorrect information.",
    "If any failure described in subsection (a)(2) is corrected on or before the day 30 days after the date prescribed for furnishing such statement—",
    "the penalty imposed by subsection (a) shall be $50 in lieu of $250, and",
    "the total amount imposed on the person for all such failures during any calendar year which are so corrected shall not exceed $500,000.",
    "If any failure described in subsection (a)(2) is corrected after the 30th day referred to in paragraph (1) but on or before August 1 of the calendar year in which the date prescribed for furnishing such statement occurs—",
    "the penalty imposed by subsection (a) shall be $100 in lieu of $250, and",
    "the total amount imposed on the person for all such failures during the calendar year which are so corrected shall not exceed $1,500,000.",
    "If—",
    "a payee statement is furnished to the person to whom such statement is required to be furnished,",
    "there is a failure described in subsection (a)(2)(B) (determined after the application of section 6724(a)) with respect to such statement, and",
    "such failure is corrected on or before August 1 of the calendar year in which the date prescribed for furnishing such statement occurs,",
    "for purposes of this section, such statement shall be treated as having been furnished with all of the correct required information.",
    "The number of payee statements to which paragraph (1) applies for any calendar year shall not exceed the greater of—",
    "10, or",
    "one-half of 1 percent of the total number of payee statements required to be furnished by the person during the calendar year.",
    "If, with respect to any payee statement—",
    "there are 1 or more failures described in subsection (a)(2)(B) relating to an incorrect dollar amount,",
    "no single amount in error differs from the correct amount by more than $100, and",
    "no single amount reported for tax withheld on the payee statement differs from the correct amount by more than $25,",
    "then no correction shall be required and, for purposes of this section, such statement shall be treated as having been furnished with all of the correct required information.",
    "Subparagraph (A) shall not apply to any payee statement if the person to whom such statement is required to be furnished makes an election (at such time and in such manner as the Secretary may prescribe) that subparagraph (A) not apply with respect to such statement.",
    "The Secretary may issue regulations to prevent the abuse of the safe harbor under this paragraph, including regulations providing that this paragraph shall not apply to the extent necessary to prevent any such abuse.",
    "If any person meets the gross receipts test of paragraph (2) with respect to any calendar year, with respect to failures during such calendar year—",
    "subsection (a)(1) shall be applied by substituting “$1,000,000” for “$3,000,000”,",
    "subsection (b)(1)(B) shall be applied by substituting “$175,000” for “$500,000”, and",
    "subsection (b)(2)(B) shall be applied by substituting “$500,000” for “$1,500,000”.",
    "A person meets the gross receipts test of this paragraph if such person meets the gross receipts test of section 6721(d)(2).",
    "If 1 or more failures to which subsection (a) applies are due to intentional disregard of the requirement to furnish a payee statement (or the correct information reporting requirement), then, with respect to each such failure—",
    "subsections (b), (c), and (d) shall not apply,",
    "the penalty imposed under subsection (a)(1) shall be $500, or, if greater—",
    "in the case of a payee statement other than a statement required under section 6045(b), 6041A(e) (in respect of a return required under section 6041A(b)), 6050H(d), 6050J(e), 6050K(b), or 6050L(c), 10 percent of the aggregate amount of the items required to be reported correctly, or",
    "in the case of a payee statement required under section 6045(b), 6050K(b), or 6050L(c), 5 percent of the aggregate amount of the items required to be reported correctly, and",
    "in the case of any penalty determined under paragraph (2)—",
    "the $3,000,000 limitation under subsection (a) shall not apply, and",
    "such penalty shall not be taken into account in applying such limitation to penalties not determined under paragraph (2).",
    "In the case of any failure relating to a statement required to be furnished in a calendar year beginning after 2014, each of the dollar amounts under subsections (a), (b), (d)(1), and (e) shall be increased by an amount equal to such dollar amount multiplied by the cost-of-living adjustment determined under section 1(f)(3) for the calendar year determined by substituting “calendar year 2011” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
    "If any amount adjusted under paragraph (1)—",
    "is not less than $75,000 and is not a multiple of $500, such amount shall be rounded to the next lowest multiple of $500, and",
    "is not described in subparagraph (A) and is not a multiple of $10, such amount shall be rounded to the next lowest multiple of $10."]
  -- US:6724
  | .statementCategories =>
    ["No penalty shall be imposed under this part with respect to any failure if it is shown that such failure is due to reasonable cause and not to willful neglect.",
    "Any penalty imposed by this part shall be paid on notice and demand by the Secretary and in the same manner as tax.",
    "No penalty shall be imposed under section 6721 solely by reason of any failure to comply with the requirements of the regulations prescribed under section 6011(e)(2), except to the extent that such a failure occurs with respect to more than the applicable number (determined under section 6011(e)(5) with respect to the calendar year to which such returns relate) of information returns or with respect to a return described in section 6011(e)(4).",
    "For purposes of this part—",
    "The term “information return” means—",
    "any statement of the amount of payments to another person required by—",
    "section 6041(a) or (b) (relating to certain information at source),",
    "section 6042(a)(1) (relating to payments of dividends),",
    "section 6044(a)(1) (relating to payments of patronage dividends),",
    "section 6049(a) (relating to payments of interest),",
    "section 6050A(a) (relating to reporting requirements of certain fishing boat operators),",
    "section 6050N(a) (relating to payments of royalties),",
    "section 6051(d) (relating to information returns with respect to income tax withheld),",
    "section 6050R (relating to returns relating to certain purchases of fish), or",
    "section 110(d) (relating to qualified lessee construction allowances for short-term leases),",
    "any return required by—",
    "section 6041A(a) or (b) (relating to returns of direct sellers),",
    "section 6043A(a) (relating to returns relating to taxable mergers and acquisitions),",
    "section 6045(a) or (d) (relating to returns of brokers),",
    "section 6045B(a) (relating to returns relating to actions affecting basis of specified securities),",
    "section 6050H(a) or (h)(1) (relating to mortgage interest received in trade or business from individuals),",
    "section 6050I(a) or (g)(1) (relating to cash received in trade or business, etc.),",
    "section 6050J(a) (relating to foreclosures and abandonments of security),",
    "section 6050K(a) (relating to exchanges of certain partnership interests),",
    "section 6050L(a) (relating to returns relating to certain dispositions of donated property),",
    "section 6050P (relating to returns relating to the cancellation of indebtedness by certain financial entities),",
    "section 6050Q (relating to certain long-term care benefits),",
    "section 6050S (relating to returns relating to payments for qualified tuition and related expenses),",
    "section 6050T (relating to returns relating to credit for health insurance costs of eligible individuals),",
    "section 6052(a) (relating to reporting payment of wages in the form of group-life insurance),",
    "section 6050V (relating to returns relating to applicable insurance contracts in which certain exempt organizations hold interests),",
    "section 6053(c)(1) (relating to reporting with respect to certain tips),",
    "subsection (b) or (e) of section 1060 (relating to reporting requirements of transferors and transferees in certain asset acquisitions),",
    "section 4101(d) (relating to information reporting with respect to fuels taxes),",
    "subparagraph (C) of section 338(h)(10) (relating to information required to be furnished to the Secretary in case of elective recognition of gain or loss),",
    "section 264(f)(5)(A)(iv) (relating to reporting with respect to certain life insurance and annuity contracts),",
    "section 6050U (relating to charges or payments for qualified long-term care insurance contracts under combined arrangements),",
    "section 6039(a) (relating to returns required with respect to certain options),",
    "section 6050W (relating to returns to payments made in settlement of payment card transactions),",
    "section 6055 (relating to returns relating to information regarding health insurance coverage),",
    "section 6056 (relating to returns relating to certain employers required to report on health insurance coverage),",
    "section 6050Y (relating to returns relating to certain life insurance contract transactions),",
    "section 6045A(d) (relating to returns for certain digital assets),",
    "section 6050Z (relating to reports relating to long-term care premium statements), or",
    "section 6050AA(a) (relating to returns relating to applicable passenger vehicle loan interest received in trade or business from individuals),",
    "any statement of the amount of payments to another person required to be made to the Secretary under—",
    "section 408(i) (relating to reports with respect to individual retirement accounts or annuities), or",
    "section 6047(d) (relating to reports by employers, plan administrators, etc.), and",
    "any statement required to be filed with the Secretary under section 6035.",
    "Such term also includes any form, statement, or schedule required to be filed with the Secretary under chapter 4 or with respect to any amount from which tax was required to be deducted and withheld under chapter 3 (or from which tax would be required to be so deducted and withheld but for an exemption under this title or any treaty obligation of the United States).",
    "The term “payee statement” means any statement required to be furnished under—",
    "section 6031(b) or (c), 6034A, or 6037(b) (relating to statements furnished by certain pass-thru entities),",
    "section 6039(b) (relating to information required in connection with certain options),",
    "section 6041(d) (relating to information at source),",
    "section 6041A(e) (relating to returns regarding payments of remuneration for services and direct sales),",
    "section 6042(c) (relating to returns regarding payments of dividends and corporate earnings and profits),",
    "subsections (b) and (d) of section 6043A (relating to returns relating to taxable mergers and acquisitions),",
    "section 6044(e) (relating to returns regarding payments of patronage dividends),",
    "section 6045(b) or (d) (relating to returns of brokers),",
    "section 6045A (relating to information required in connection with transfers of covered securities to brokers),",
    "subsections (c) and (e) of section 6045B (relating to returns relating to actions affecting basis of specified securities),",
    "section 6049(c) (relating to returns regarding payments of interest),",
    "section 6050A(b) (relating to reporting requirements of certain fishing boat operators),",
    "section 6050H(d) or (h)(2) (relating to returns relating to mortgage interest received in trade or business from individuals),",
    "section 6050I(e) or paragraph (4) or (5) of section 6050I(g) (relating to cash received in trade or business, etc.),",
    "section 6050J(e) (relating to returns relating to foreclosures and abandonments of security),",
    "section 6050K(b) (relating to returns relating to exchanges of certain partnership interests),",
    "section 6050L(c) (relating to returns relating to certain dispositions of donated property),",
    "section 6050N(b) (relating to returns regarding payments of royalties),",
    "section 6050P(d) (relating to returns relating to the cancellation of indebtedness by certain financial entities),",
    "section 6050Q(b) (relating to certain long-term care benefits),",
    "section 6050R(c) (relating to returns relating to certain purchases of fish),",
    "section 6051 (relating to receipts for employees),",
    "section 6052(b) (relating to returns regarding payment of wages in the form of group-term life insurance),",
    "section 6053(b) or (c) (relating to reports of tips),",
    "section 6048(b)(1)(B) (relating to foreign trust reporting requirements),",
    "section 408(i) (relating to reports with respect to individual retirement plans) to any person other than the Secretary with respect to the amount of payments made to such person,",
    "section 6047(d) (relating to reports by plan administrators) to any person other than the Secretary with respect to the amount of payments made to such person,",
    "section 6050S(d) (relating to returns relating to qualified tuition and related expenses),",
    "section 264(f)(5)(A)(iv) (relating to reporting with respect to certain life insurance and annuity contracts),",
    "section 6050T (relating to returns relating to credit for health insurance costs of eligible individuals),",
    "section 6050U (relating to charges or payments for qualified long-term care insurance contracts under combined arrangements),",
    "section 6050W(f) (relating to returns relating to payments made in settlement of payment card transactions),",
    "section 6055(c) (relating to statements relating to information regarding health insurance coverage),",
    "section 6056(c) (relating to statements relating to certain employers required to report on health insurance coverage),",
    "section 6035 (other than a statement described in paragraph (1)(D)),",
    "section 6226(a)(2) (relating to statements relating to alternative to payment of imputed underpayment by partnership) or under any other provision of this title which provides for the application of rules similar to such section,",
    "subsection (a)(2), (b)(2), or (c)(2) of section 6050Y (relating to returns relating to certain life insurance contract transactions),",
    "section 6050Z (relating to reports relating to long-term care premium statements),",
    "section 6050AA(c) (relating to statements relating to applicable passenger vehicle loan interest received in trade or business from individuals),",
    "section 6039K(c) (relating to disposition of qualified opportunity fund investments), or",
    "section 6039L (relating to information required from certain qualified opportunity zone businesses and qualified rural opportunity zone businesses).",
    "Such term also includes any form, statement, or schedule required to be furnished to the recipient of any amount from which tax was required to be deducted and withheld under chapter 3 or 4 (or from which tax would be required to be so deducted and withheld but for an exemption under this title or any treaty obligation of the United States).",
    "The term “specified information reporting requirement” means—",
    "the notice required by section 6050K(c)(1) (relating to requirement that transferor notify partnership of exchange),",
    "any requirement contained in the regulations prescribed under section 6109 that a person—",
    "include his TIN on any return, statement, or other document (other than an information return or payee statement),",
    "furnish his TIN to another person, or",
    "include on any return, statement, or other document (other than an information return or payee statement) made with respect to another person the TIN of such person, 1 1 So in original. Probably should be followed by “and”.",
    "any requirement under section 6109(h) that—",
    "a person include on his return the name, address, and TIN of another person, or",
    "a person furnish his TIN to another person.",
    "The term “required filing date” means the date prescribed for filing an information return with the Secretary (determined with regard to any extension of time for filing).",
    "If any partnership return under section 6031(a) is required under section 6011(e) to be filed on magnetic media or in other machine-readable form, for purposes of this part, each schedule required to be included with such return with respect to each partner shall be treated as a separate information return.",
    "No penalty shall be imposed under section 6721 or 6722 solely by reason of failing to provide the TIN of an individual on a return or statement required by section 6050S(a)(1) if the eligible educational institution required to make such return contemporaneously makes a true and accurate certification under penalty of perjury (and in such form and manner as may be prescribed by the Secretary) that it has complied with standards promulgated by the Secretary for obtaining such individual’s TIN.",
    "No penalty shall be imposed under section 6721 or 6722 if—",
    "a person makes a return or report under section 6047(d) or 408(i) with respect to any distribution,",
    "such distribution is made following a rollover, transfer, or exchange described in section 72(t)(4)(C) or section 72(q)(3)(C),",
    "in making such return or report the person relies upon a certification provided by the taxpayer that the distributions satisfy the requirements of section 72(t)(4)(C)(iii) or section 72(q)(3)(B)(iii), as applicable, and",
    "such person does not have actual knowledge that the distributions do not satisfy such requirements."]
  -- US:6715
  | .dyedTaxCharge =>
    ["If—",
    "any dyed fuel is sold or held for sale by any person for any use which such person knows or has reason to know is not a nontaxable use of such fuel,",
    "any dyed fuel is held for use or used by any person for a use other than a nontaxable use and such person knew, or had reason to know, that such fuel was so dyed,",
    "any person willfully alters, chemically or otherwise, or attempts to so alter, the strength or composition of any dye or marking done pursuant to section 4082 in any dyed fuel, or",
    "any person who has knowledge that a dyed fuel which has been altered as described in paragraph (3) sells or holds for sale such fuel for any use which the person knows or has reason to know is not a nontaxable use of such fuel,",
    "then such person shall pay a penalty in addition to the tax (if any).",
    "Except as provided in paragraph (2), the amount of the penalty under subsection (a) on each act shall be the greater of—",
    "$1,000, or",
    "$10 for each gallon of the dyed fuel involved.",
    "In determining the penalty under subsection (a) on any person, paragraph (1) shall be applied by increasing the amount in paragraph (1)(A) by the product of such amount and the number of prior penalties (if any) imposed by this section on such person (or a related person or any predecessor of such person or related person).",
    "For purposes of this section—",
    "The term “dyed fuel” means any dyed diesel fuel or kerosene, whether or not the fuel was dyed pursuant to section 4082.",
    "The term “nontaxable use” has the meaning given such term by section 4082(b).",
    "If a penalty is imposed under this section on any business entity, each officer, employee, or agent of such entity who willfully participated in any act giving rise to such penalty shall be jointly and severally liable with such entity for such penalty.",
    "In the case of any person who is found to be subject to the penalty under this section after a chemical analysis of such fuel and who has been penalized under this section at least twice after the date of the enactment of this subsection, no administrative appeal or review shall be allowed with respect to such finding except in the case of a claim regarding—",
    "fraud or mistake in the chemical analysis, or",
    "mathematical calculation of the amount of the penalty."]
  -- US:6717
  | .inspectionRefusal =>
    ["In addition to any other penalty provided by law, any person who refuses to admit entry or refuses to permit any other action by the Secretary authorized by section 4083(d)(1) shall pay a penalty of $1,000 for such refusal.",
    "If a penalty is imposed under this section on any business entity, each officer, employee, or agent of such entity or other contracting party who willfully participated in any act giving rise to such penalty shall be jointly and severally liable with such entity for such penalty.",
    "If a business entity described in paragraph (1) is part of an affiliated group (as defined in section 1504(a)), the parent corporation of such entity shall be jointly and severally liable with such entity for the penalty imposed under this section.",
    "No penalty shall be imposed under this section with respect to any failure if it is shown that such failure is due to reasonable cause."]
  -- US:6718
  | .displayFailures =>
    ["Every operator of a vessel who fails to display proof of registration pursuant to section 4101(a)(3) shall pay a penalty of $500 for each such failure. With respect to any vessel, only one penalty shall be imposed by this section during any calendar month.",
    "In determining the penalty under subsection (a) on any person, subsection (a) shall be applied by increasing the amount in subsection (a) by the product of such amount and the aggregate number of penalties (if any) imposed with respect to prior months by this section on such person (or a related person or any predecessor of such person or related person).",
    "No penalty shall be imposed under this section with respect to any failure if it is shown that such failure is due to reasonable cause."]
  -- US:6719
  | .registrationDays =>
    ["Every person who is required to register or reregister under section 4101 and fails to do so shall pay a penalty in addition to the tax (if any).",
    "The amount of the penalty under subsection (a) shall be—",
    "$10,000 for each initial failure to register or reregister, and",
    "$1,000 for each day thereafter such person fails to register or reregister.",
    "No penalty shall be imposed under this section with respect to any failure if it is shown that such failure is due to reasonable cause."]
  -- US:6725
  | .facilityReporting =>
    ["In the case of each failure described in subsection (b) by any person with respect to a vessel or facility, such person shall pay a penalty of $10,000 in addition to the tax (if any).",
    "For purposes of subsection (a), the failures described in this subsection are—",
    "any failure to make a report under section 4101(d) on or before the date prescribed therefor, and",
    "any failure to include all of the information required to be shown on such report or the inclusion of incorrect information.",
    "No penalty shall be imposed under this section with respect to any failure if it is shown that such failure is due to reasonable cause."]
  -- US:6715A
  | .systemPenalty =>
    ["If any person tampers with a mechanical dye injection system used to indelibly dye fuel for purposes of section 4082, such person shall pay a penalty in addition to the tax (if any).",
    "If any operator of a mechanical dye injection system used to indelibly dye fuel for purposes of section 4082 fails to maintain the security standards for such system as established by the Secretary, then such operator shall pay a penalty in addition to the tax (if any).",
    "The amount of the penalty under subsection (a) shall be—",
    "for each violation described in paragraph (1), the greater of—",
    "$25,000, or",
    "$10 for each gallon of fuel involved, and",
    "for each—",
    "failure to maintain security standards described in paragraph (2), $1,000, and",
    "failure to correct a violation described in paragraph (2), $1,000 per day for each day after which such violation was discovered or such person should have reasonably known of such violation.",
    "If a penalty is imposed under this section on any business entity, each officer, employee, or agent of such entity or other contracting party who willfully participated in any act giving rise to such penalty shall be jointly and severally liable with such entity for such penalty.",
    "If a business entity described in paragraph (1) is part of an affiliated group (as defined in section 1504(a)), the parent corporation of such entity shall be jointly and severally liable with such entity for the penalty imposed under this section."]
  -- US:6720A
  | .fuelCompliance =>
    ["Any person who knowingly transfers for resale, sells for resale, or holds out for resale any liquid for use in a diesel-powered highway vehicle or a diesel-powered train which does not meet applicable EPA regulations (as defined in section 45H(c)(3)), shall pay a penalty of $10,000 for each such transfer, sale, or holding out for resale, in addition to the tax on such liquid (if any).",
    "Any person who knowingly holds out for sale (other than for resale) any liquid described in subsection (a), shall pay a penalty of $10,000 for each such holding out for sale, in addition to the tax on such liquid (if any)."]
  -- US:6652
  | .unfiledDeclarations =>
    ["In the case of each failure to file a statement of a payment to another person required under the authority of—",
    "section 6042(a)(2) (relating to payments of dividends aggregating less than $10), or",
    "section 6044(a)(2) (relating to payments of patronage dividends aggregating less than $10),",
    "on the date prescribed therefor (determined with regard to any extension of time for filing), unless it is shown that such failure is due to reasonable cause and not to willful neglect, there shall be paid (upon notice and demand by the Secretary and in the same manner as tax) by the person failing to so file the statement, $1 for each such statement not so filed, but the total amount imposed on the delinquent person for all such failures during the calendar year shall not exceed $1,000.",
    "In the case of failure by an employee to report to his employer on the date and in the manner prescribed therefor any amount of tips required to be so reported by section 6053(a) which are wages (as defined in section 3121(a)) or which are compensation (as defined in section 3231(e)), unless it is shown that such failure is due to reasonable cause and not due to willful neglect, there shall be paid by the employee, in addition to the tax imposed by section 3101 or section 3201 (as the case may be) with respect to the amount of tips which he so failed to report, an amount equal to 50 percent of such tax.",
    "In the case of—",
    "a failure to file a return required under section 6033(a)(1) (relating to returns by exempt organizations) or section 6012(a)(6) (relating to returns by political organizations) on the date and in the manner prescribed therefor (determined with regard to any extension of time for filing), or",
    "a failure to include any of the information required to be shown on a return filed under section 6033(a)(1) or section 6012(a)(6) or to show the correct information,",
    "there shall be paid by the exempt organization $20 for each day during which such failure continues. The maximum penalty under this subparagraph on failures with respect to any 1 return shall not exceed the lesser of $10,000 or 5 percent of the gross receipts of the organization for the year. In the case of an organization having gross receipts exceeding $1,000,000 for any year, with respect to the return required under section 6033(a)(1) or section 6012(a)(6) for such year, in applying the first sentence of this subparagraph, the amount of the penalty for each day during which a failure continues shall be $100 in lieu of the amount otherwise specified, and, in lieu of applying the second sentence of this subparagraph, the maximum penalty under this subparagraph shall not exceed $50,000.",
    "The Secretary may make a written demand on any organization subject to penalty under subparagraph (A) specifying therein a reasonable future date by which the return shall be filed (or the information furnished) for purposes of this subparagraph.",
    "If any person fails to comply with any demand under clause (i) on or before the date specified in such demand, there shall be paid by the person failing to so comply $10 for each day after the expiration of the time specified in such demand during which such failure continues. The maximum penalty imposed under this subparagraph on all persons for failures with respect to any 1 return shall not exceed $5,000.",
    "In the case of a failure to comply with the requirements of section 6104(d) with respect to any annual return on the date and in the manner prescribed therefor (determined with regard to any extension of time for filing) or report required under section 527(j), there shall be paid by the person failing to meet such requirements $20 for each day during which such failure continues. The maximum penalty imposed under this subparagraph on all persons for failures with respect to any 1 return or report shall not exceed $10,000.",
    "In the case of a failure to comply with the requirements of section 6104(d) with respect to any exempt status application materials (as defined in such section) or notice materials (as defined in such section) on the date and in the manner prescribed therefor, there shall be paid by the person failing to meet such requirements $20 for each day during which such failure continues.",
    "This paragraph shall not apply with respect to any notice required under section 6033(i).",
    "In the case of a failure to file a return required under section 6034 (relating to returns by certain trusts) or section 6043(b) (relating to terminations, etc., of exempt organizations), on the date and in the manner prescribed therefor (determined with regard to any extension of time for filing), there shall be paid by the exempt organization or trust failing so to file $10 for each day during which such failure continues, but the total amount imposed under this subparagraph on any organization or trust for failure to file any 1 return shall not exceed $5,000.",
    "The Secretary may make written demand on an organization or trust failing to file under subparagraph (A) specifying therein a reasonable future date by which such filing shall be made for purposes of this subparagraph. If such filing is not made on or before such date, there shall be paid by the person failing so to file $10 for each day after the expiration of the time specified in the written demand during which such failure continues, but the total amount imposed under this subparagraph on all persons for failure to file any 1 return shall not exceed $5,000.",
    "In the case of a trust which is required to file a return under section 6034(a), subparagraphs (A) and (B) of this paragraph shall not apply and paragraph (1) shall apply in the same manner as if such return were required under section 6033, except that—",
    "the 5 percent limitation in the second sentence of paragraph (1)(A) shall not apply,",
    "in the case of any trust with gross income in excess of $250,000, in applying the first sentence of paragraph (1)(A), the amount of the penalty for each day during which a failure continues shall be $100 in lieu of the amount otherwise specified, and in lieu of applying the second sentence of paragraph (1)(A), the maximum penalty under paragraph (1)(A) shall not exceed $50,000, and",
    "the third sentence of paragraph (1)(A) shall be disregarded.",
    "In addition to any penalty imposed on the trust pursuant to this subparagraph, if the person required to file such return knowingly fails to file the return, such penalty shall also be imposed on such person who shall be personally liable for such penalty.",
    "In the case of a failure to file a disclosure required under section 6033(a)(2), there shall be paid by the tax-exempt entity (the entity manager in the case of a tax-exempt entity described in paragraph (4), (5), (6), or (7) of section 4965(c)) $100 for each day during which such failure continues. The maximum penalty under this subparagraph on failures with respect to any 1 disclosure shall not exceed $50,000.",
    "The Secretary may make a written demand on any entity or manager subject to penalty under subparagraph (A) specifying therein a reasonable future date by which the disclosure shall be filed for purposes of this subparagraph.",
    "If any entity or manager fails to comply with any demand under clause (i) on or before the date specified in such demand, there shall be paid by such entity or manager failing to so comply $100 for each day after the expiration of the time specified in such demand during which such failure continues. The maximum penalty imposed under this subparagraph on all entities and managers for failures with respect to any 1 disclosure shall not exceed $10,000.",
    "Any term used in this section which is also used in section 4965 shall have the meaning given such term under section 4965.",
    "In the case of a failure to submit a notice required under section 506(a) (relating to organizations required to notify Secretary of intent to operate as 501(c)(4)) on the date and in the manner prescribed therefor, there shall be paid by the organization failing to so submit $20 for each day during which such failure continues, but the total amount imposed under this subparagraph on any organization for failure to submit any one notice shall not exceed $5,000.",
    "The Secretary may make written demand on an organization subject to penalty under subparagraph (A) specifying in such demand a reasonable future date by which the notice shall be submitted for purposes of this subparagraph. If such notice is not submitted on or before such date, there shall be paid by the person failing to so submit $20 for each day after the expiration of the time specified in the written demand during which such failure continues, but the total amount imposed under this subparagraph on all persons for failure to submit any one notice shall not exceed $5,000.",
    "No penalty shall be imposed under this subsection with respect to any failure if it is shown that such failure is due to reasonable cause.",
    "Any penalty imposed under this subsection shall be paid on notice and demand of the Secretary and in the same manner as tax.",
    "If more than 1 person is liable under this subsection for any penalty with respect to any failure, all such persons shall be jointly and severally liable with respect to such failure.",
    "For purposes of this subsection, the term “person” means any officer, director, trustee, employee, or other individual who is under a duty to perform the act in respect of which the violation occurs.",
    "In the case of any failure relating to a return required to be filed in a calendar year beginning after 2014, each of the dollar amounts under paragraphs (1), (2), and (3) shall be increased by an amount equal to such dollar amount multiplied by the cost-of-living adjustment determined under section 1(f)(3) for the calendar year determined by substituting “calendar year 2013” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
    "If any amount adjusted under subparagraph (A)—",
    "is not less than $5,000 and is not a multiple of $500, such amount shall be rounded to the next lowest multiple of $500, and",
    "is not described in clause (i) and is not a multiple of $5, such amount shall be rounded to the next lowest multiple of $5.",
    "In the case of any failure to file a registration statement required under section 6057(a) (relating to annual registration of certain plans) which includes all participants required to be included in such statement, on the date prescribed therefor (determined without regard to any extension of time for filing), unless it is shown that such failure is due to reasonable cause, there shall be paid (on notice and demand by the Secretary and in the same manner as tax) by the person failing so to file, an amount equal to $10 for each participant with respect to whom there is a failure to file, multiplied by the number of days during which such failure continues, but the total amount imposed under this paragraph on any person for any failure to file with respect to any plan year shall not exceed $50,000.",
    "In the case of failure to file a notification required under section 6057(b) (relating to notification of change of status) on the date prescribed therefor (determined without regard to any extension of time for filing), unless it is shown that such failure is due to reasonable cause, there shall be paid (on notice and demand by the Secretary and in the same manner as tax) by the person failing so to file, $10 for each day during which such failure continues, but the total amounts imposed under this paragraph on any person for failure to file any notification shall not exceed $10,000.",
    "In the case of failure to file a return or statement required under section 6058 (relating to information required in connection with certain plans of deferred compensation), 6047 (relating to information relating to certain trusts and annuity and bond purchase plans), or 6039D (relating to returns and records with respect to certain fringe benefit plans) on the date and in the manner prescribed therefor (determined with regard to any extension of time for filing), unless it is shown that such failure is due to reasonable cause, there shall be paid (on notice and demand by the Secretary and in the same manner as tax) by the person failing so to file, $250 for each day during which such failure continues, but the total amount imposed under this subsection on any person for failure to file any return shall not exceed $150,000. This subsection shall not apply to any return or statement which is an information return described in section 6724(d)(1)(C)(ii) or a payee statement described in section 6724(d)(2)(AA).",
    "In the case of each failure to make a return required by section 6039C which contains the information required by such section on the date prescribed therefor (determined with regard to any extension of time for filing), unless it is shown that such failure is due to reasonable cause and not to willful neglect, the amount determined under paragraph (2) shall be paid (upon notice and demand by the Secretary and in the same manner as tax) by the person failing to make such return.",
    "For purposes of paragraph (1), the amount determined under this paragraph with respect to any failure shall be $25 for each day during which such failure continues.",
    "The amount determined under paragraph (2) with respect to any person for failing to meet the requirements of section 6039C for any calendar year shall not exceed the lesser of—",
    "$25,000, or",
    "5 percent of the aggregate of the fair market value of the United States real property interests owned by such person at any time during such year.",
    "For purposes of the preceding sentence, fair market value shall be determined as of the end of the calendar year (or, in the case of any property disposed of during the calendar year, as of the date of such disposition).",
    "",
    "In the case of each failure to provide notice as required by section 3405(e)(10)(B), at the time prescribed therefor, unless it is shown that such failure is due to reasonable cause and not to willful neglect, there shall be paid, on notice and demand of the Secretary and in the same manner as tax, by the person failing to provide such notice, an amount equal to $100 for each such failure, but the total amount imposed on such person for all such failures during any calendar year shall not exceed $50,000.",
    "In the case of each failure to provide a written explanation as required by section 402(f), at the time prescribed therefor, unless it is shown that such failure is due to reasonable cause and not to willful neglect, there shall be paid, on notice and demand of the Secretary and in the same manner as tax, by the person failing to provide such written explanation, an amount equal to $100 for each such failure, but the total amount imposed on such person for all such failures during any calendar year shall not exceed $50,000.",
    "In the case of each failure to provide a certification as required by section 142(d)(7) at the time prescribed therefor, unless it is shown that such failure is due to reasonable cause and not to willful neglect, there shall be paid, on notice and demand of the Secretary and in the same manner as tax, by the person failing to provide such certification, an amount equal to $100 for each such failure.",
    "In the case of a failure to make a report required under section 1202(d)(1)(C) which contains the information required by such section on the date prescribed therefor (determined with regard to any extension of time for filing), there shall be paid (on notice and demand by the Secretary and in the same manner as tax) by the person failing to make such report, an amount equal to $50 for each report with respect to which there was such a failure. In the case of any failure due to negligence or intentional disregard, the preceding sentence shall be applied by substituting “$100” for “$50”. In the case of a report covering periods in 2 or more years, the penalty determined under preceding provisions of this subsection shall be multiplied by the number of such years. No penalty shall be imposed under this subsection on any failure which is shown to be due to reasonable cause and not willful neglect.",
    "In the case of any failure to make a return required under section 6043(c) containing the information required by such section on the date prescribed therefor (determined with regard to any extension of time for filing), unless it is shown that such failure is due to reasonable cause, there shall be paid (on notice and demand by the Secretary and in the same manner as tax) by the person failing to file such return, an amount equal to $500 for each day during which such failure continues, but the total amount imposed under this subsection with respect to any return shall not exceed $100,000.",
    "For penalties for failure to file certain information returns with respect to alcohol and tobacco taxes, see, generally, subtitle E.",
    "In the case of a failure to make a report required under section 3511, 6053(c)(8), or 7705 which contains the information required by such section on the date prescribed therefor (determined with regard to any extension of time for filing), there shall be paid (on notice and demand by the Secretary and in the same manner as tax) by the person failing to make such report, an amount equal to $50 for each report with respect to which there was such a failure. In the case of any failure due to negligence or intentional disregard the preceding sentence shall be applied by substituting “$100” for “$50”.",
    "In the case of each failure to provide a written notice as required by section 9831(d)(4), unless it is shown that such failure is due to reasonable cause and not willful neglect, there shall be paid, on notice and demand of the Secretary and in the same manner as tax, by the person failing to provide such written notice, an amount equal to $50 per employee per incident of failure to provide such notice, but the total amount imposed on such person for all such failures during any calendar year shall not exceed $2,500.",
    "In the case of each failure to provide a notice as required by section 83(i)(6), at the time prescribed therefor, unless it is shown that such failure is due to reasonable cause and not to willful neglect, there shall be paid, on notice and demand of the Secretary and in the same manner as tax, by the person failing to provide such notice, an amount equal to $100 for each such failure, but the total amount imposed on such person for all such failures during any calendar year shall not exceed $50,000."]
  -- US:6726
  | .zonePenalty =>
    ["If any person required to file a return under section 6039K fails to file a complete and correct return under such section in the time and in the manner prescribed therefor, such person shall pay a penalty of $500 for each day during which such failure continues.",
    "The maximum penalty under this section on failures with respect to any 1 return shall not exceed $10,000.",
    "In the case of any failure described in subsection (a) with respect to a fund the gross assets of which (determined on the last day of the taxable year) are in excess of $10,000,000, paragraph (1) shall be applied by substituting “$50,000” for “$10,000”.",
    "If a failure described in subsection (a) is due to intentional disregard, then—",
    "subsection (a) shall be applied by substituting “$2,500” for “$500”,",
    "subsection (b)(1) shall be applied by substituting “$50,000” for “$10,000”, and",
    "subsection (b)(2) shall be applied by substituting “$250,000” for “$50,000”.",
    "In the case of any failure relating to a return required to be filed in a calendar year beginning after 2025, each of the dollar amounts in subsections (a), (b), and (c) shall be increased by an amount equal to—",
    "such dollar amount, multiplied by",
    "the cost-of-living adjustment determined under section 1(f)(3) for the calendar year determined by substituting “calendar year 2024” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
    "If the $500 dollar amount in subsection (a) and (c)(1) or the $2,500 amount in subsection (c)(1), after being increased under paragraph (1), is not a multiple of $10, such dollar amount shall be rounded to the next lowest multiple of $10.",
    "If the $10,000,000 dollar amount in subsection (b)(2), after being increased under paragraph (1), is not a multiple of $10,000, such dollar amount shall be rounded to the next lowest multiple of $10,000.",
    "If any dollar amount in subsection (b) or (c) (other than any amount to which subparagraph (A) or (B) applies), after being increased under paragraph (1), is not a multiple of $1,000, such dollar amount shall be rounded to the next lowest multiple of $1,000."]
  -- US:6039K
  | .zoneFundReturn =>
    ["Every qualified opportunity fund shall file an annual return (at such time and in such manner as the Secretary may prescribe) containing the information described in subsection (b).",
    "The information described in this subsection is—",
    "the name, address, and taxpayer identification number of the qualified opportunity fund,",
    "whether the qualified opportunity fund is organized as a corporation or a partnership,",
    "the value of the total assets held by the qualified opportunity fund as of each date described in section 1400Z–2(d)(1),",
    "the value of all qualified opportunity zone property held by the qualified opportunity fund on each such date,",
    "with respect to each investment held by the qualified opportunity fund in qualified opportunity zone stock or a qualified opportunity zone partnership interest—",
    "the name, address, and taxpayer identification number of the corporation in which such stock is held or the partnership in which such interest is held, as the case may be,",
    "each North American Industry Classification System (NAICS) code that applies to the trades or businesses conducted by such corporation or partnership,",
    "the population census tract or population census tracts in which the qualified opportunity zone business property of such corporation or partnership is located,",
    "the amount of the investment in such stock or partnership interest as of each date described in section 1400Z–2(d)(1),",
    "the value of tangible property held by such corporation or partnership on each such date which is owned by such corporation or partnership,",
    "the value of tangible property held by such corporation or partnership on each such date which is leased by such corporation or partnership,",
    "the approximate number of residential units (if any) for any real property held by such corporation or partnership, and",
    "the approximate average monthly number of full-time equivalent employees of such corporation or partnership for the year (within numerical ranges identified by the Secretary) or such other indication of the employment impact of such corporation or partnership as determined appropriate by the Secretary,",
    "with respect to the items of qualified opportunity zone business property held by the qualified opportunity fund—",
    "the North American Industry Classification System (NAICS) code that applies to the trades or businesses in which such property is held,",
    "the population census tract in which the property is located,",
    "whether the property is owned or leased,",
    "the aggregate value of the items of qualified opportunity zone property held by the qualified opportunity fund as of each date described in section 1400Z–2(d)(1), and",
    "in the case of real property, the number of residential units (if any),",
    "the approximate average monthly number of full-time equivalent employees for the year of the trades or businesses of the qualified opportunity fund in which qualified opportunity zone business property is held (within numerical ranges identified by the Secretary) or such other indication of the employment impact of such trades or businesses as determined appropriate by the Secretary,",
    "with respect to each person who disposed of an investment in the qualified opportunity fund during the year—",
    "the name, address, and taxpayer identification number of such person,",
    "the date or dates on which the investment disposed was acquired, and",
    "the date or dates on which any such investment was disposed and the amount of the investment disposed, and",
    "such other information as the Secretary may require.",
    "Every person required to make a return under subsection (a) shall furnish to each person whose name is required to be set forth in such return by reason of subsection (b)(8) (at such time and in such manner as the Secretary may prescribe) a written statement showing—",
    "the name, address, and phone number of the information contact of the person required to make such return, and",
    "the information required to be shown on such return by reason of subsection (b)(8) with respect to the person whose name is required to be so set forth.",
    "For purposes of this section—",
    "Any term used in this section which is also used in subchapter Z of chapter 1 shall have the meaning given such term under such subchapter.",
    "The term “full-time equivalent employees” means, with respect to any month, the sum of—",
    "the number of full-time employees (as defined in section 4980H(c)(4)) for the month, plus",
    "the number of employees determined (under rules similar to the rules of section 4980H(c)(2)(E)) by dividing the aggregate number of hours of service of employees who are not full-time employees for the month by 120.",
    "Every qualified rural opportunity fund (as defined in section 1400Z–2(b)(2)(C)) shall file the annual return required under subsection (a), and the statements required under subsection (c), applied—",
    "by substituting “qualified rural opportunity” for “qualified opportunity” each place it appears,",
    "by substituting “section 1400Z–2(b)(2)(C)” for “section 1400Z–2(d)(1)” each place it appears, and",
    "by treating any reference (after the application of paragraph (1)) to qualified rural opportunity zone stock, a qualified rural opportunity zone partnership interest, a qualified rural opportunity zone business, or qualified opportunity zone business property as stock, an interest, a business, or property, respectively, described in subclause (I) or (II), as the case may be, of section 1400Z–2(b)(2)(C)(i)."]
  -- US:6039L
  | .zoneBusinessStatement =>
    ["Every applicable qualified opportunity zone business shall furnish to the qualified opportunity fund described in subsection (b) a written statement at such time, in such manner, and setting forth such information as the Secretary may by regulations prescribe for purposes of enabling such qualified opportunity fund to meet the requirements of section 6039K(b)(5).",
    "For purposes of subsection (a), the term “applicable qualified opportunity zone business” means any qualified opportunity zone business—",
    "which is a trade or business of a qualified opportunity fund,",
    "in which a qualified opportunity fund holds qualified opportunity zone stock, or",
    "in which a qualified opportunity fund holds a qualified opportunity zone partnership interest.",
    "Any term used in this section which is also used in subchapter Z of chapter 1 shall have the meaning given such term under such subchapter.",
    "Every applicable qualified rural opportunity zone business (as defined in subsection (b) determined after application of the substitutions described in this sentence) shall furnish the written statement required under subsection (a), applied—",
    "by substituting “qualified rural opportunity” for “qualified opportunity” each place it appears, and",
    "by treating any reference (after the application of paragraph (1)) to qualified rural opportunity zone stock, a qualified rural opportunity zone partnership interest, or a qualified rural opportunity zone business as stock, an interest, or a business, respectively, described in subclause (I) or (II), as the case may be, of section 1400Z–2(b)(2)(C)(i)."]
  -- US:6651
  | .returnAdditions =>
    ["In case of failure—",
    "to file any return required under authority of subchapter A of chapter 61 (other than part III thereof), subchapter A of chapter 51 (relating to distilled spirits, wines, and beer), or of subchapter A of chapter 52 (relating to tobacco, cigars, cigarettes, and cigarette papers and tubes), or of subchapter A of chapter 53 (relating to machine guns and certain other firearms), on the date prescribed therefor (determined with regard to any extension of time for filing), unless it is shown that such failure is due to reasonable cause and not due to willful neglect, there shall be added to the amount required to be shown as tax on such return 5 percent of the amount of such tax if the failure is for not more than 1 month, with an additional 5 percent for each additional month or fraction thereof during which such failure continues, not exceeding 25 percent in the aggregate;",
    "to pay the amount shown as tax on any return specified in paragraph (1) on or before the date prescribed for payment of such tax (determined with regard to any extension of time for payment), unless it is shown that such failure is due to reasonable cause and not due to willful neglect, there shall be added to the amount shown as tax on such return 0.5 percent of the amount of such tax if the failure is for not more than 1 month, with an additional 0.5 percent for each additional month or fraction thereof during which such failure continues, not exceeding 25 percent in the aggregate; or",
    "to pay any amount in respect of any tax required to be shown on a return specified in paragraph (1) which is not so shown (including an assessment made pursuant to section 6213(b)) within 21 calendar days from the date of notice and demand therefor (10 business days if the amount for which such notice and demand is made equals or exceeds $100,000), unless it is shown that such failure is due to reasonable cause and not due to willful neglect, there shall be added to the amount of tax stated in such notice and demand 0.5 percent of the amount of such tax if the failure is for not more than 1 month, with an additional 0.5 percent for each additional month or fraction thereof during which such failure continues, not exceeding 25 percent in the aggregate.",
    "In the case of a failure to file a return of tax imposed by chapter 1 within 60 days of the date prescribed for filing of such return (determined with regard to any extensions of time for filing), unless it is shown that such failure is due to reasonable cause and not due to willful neglect, the addition to tax under paragraph (1) shall not be less than the lesser of $435 or 100 percent of the amount required to be shown as tax on such return.",
    "For purposes of—",
    "subsection (a)(1), the amount of tax required to be shown on the return shall be reduced by the amount of any part of the tax which is paid on or before the date prescribed for payment of the tax and by the amount of any credit against the tax which may be claimed on the return,",
    "subsection (a)(2), the amount of tax shown on the return shall, for purposes of computing the addition for any month, be reduced by the amount of any part of the tax which is paid on or before the beginning of such month and by the amount of any credit against the tax which may be claimed on the return, and",
    "subsection (a)(3), the amount of tax stated in the notice and demand shall, for the purpose of computing the addition for any month, be reduced by the amount of any part of the tax which is paid before the beginning of such month.",
    "With respect to any return, the amount of the addition under paragraph (1) of subsection (a) shall be reduced by the amount of the addition under paragraph (2) of subsection (a) for any month (or fraction thereof) to which an addition to tax applies under both paragraphs (1) and (2). In any case described in the last sentence of subsection (a), the amount of the addition under paragraph (1) of subsection (a) shall not be reduced under the preceding sentence below the amount provided in such last sentence.",
    "If the amount required to be shown as tax on a return is less than the amount shown as tax on such return, subsections (a)(2) and (b)(2) shall be applied by substituting such lower amount.",
    "In the case of each month (or fraction thereof) beginning after the day described in paragraph (2) of this subsection, paragraphs (2) and (3) of subsection (a) shall be applied by substituting “1 percent” for “0.5 percent” each place it appears.",
    "For purposes of paragraph (1), the day described in this paragraph is the earlier of—",
    "the day 10 days after the date on which notice is given under section 6331(d), or",
    "the day on which notice and demand for immediate payment is given under the last sentence of section 6331(a).",
    "This section shall not apply to any failure to pay any estimated tax required to be paid by section 6654 or 6655.",
    "If any failure to file any return is fraudulent, paragraph (1) of subsection (a) shall be applied—",
    "by substituting “15 percent” for “5 percent” each place it appears, and",
    "by substituting “75 percent” for “25 percent”.",
    "In the case of any return made by the Secretary under section 6020(b)—",
    "such return shall be disregarded for purposes of determining the amount of the addition under paragraph (1) of subsection (a), but",
    "such return shall be treated as the return filed by the taxpayer for purposes of determining the amount of the addition under paragraphs (2) and (3) of subsection (a).",
    "In the case of an individual who files a return of tax on or before the due date for the return (including extensions), paragraphs (2) and (3) of subsection (a) shall each be applied by substituting “0.25” for “0.5” each place it appears for purposes of determining the addition to tax for any month during which an installment agreement under section 6159 is in effect for the payment of such tax.",
    "For purposes of this section, any failure to comply with section 6226(b)(4)(A)(ii) shall be treated as a failure to pay the amount described in subclause (II) thereof and such amount shall be treated for purposes of this section as an amount shown as tax on a return specified in subsection (a)(1).",
    "In the case of any return required to be filed in a calendar year beginning after 2020, the $435 dollar amount under subsection (a) shall be increased by an amount equal to such dollar amount multiplied by the cost-of-living adjustment determined under section 1(f)(3) for the calendar year determined by substituting “calendar year 2019” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
    "If any amount adjusted under paragraph (1) is not a multiple of $5, such amount shall be rounded to the next lowest multiple of $5."]
  -- US:6656
  | .requiredDeposits =>
    ["In the case of any failure by any person to deposit (as required by this title or by regulations of the Secretary under this title) on the date prescribed therefor any amount of tax imposed by this title in such government depository as is authorized under section 6302(c) to receive such deposit, unless it is shown that such failure is due to reasonable cause and not due to willful neglect, there shall be imposed upon such person a penalty equal to the applicable percentage of the amount of the underpayment.",
    "For purposes of subsection (a)—",
    "Except as provided in subparagraph (B), the term “applicable percentage” means—",
    "2 percent if the failure is for not more than 5 days,",
    "5 percent if the failure is for more than 5 days but not more than 15 days, and",
    "10 percent if the failure is for more than 15 days.",
    "In any case where the tax is not deposited on or before the earlier of—",
    "the day 10 days after the date of the first delinquency notice to the taxpayer under section 6303, or",
    "the day on which notice and demand for immediate payment is given under section 6861 or 6862 or the last sentence of section 6331(a),",
    "the applicable percentage shall be 15 percent.",
    "The term “underpayment” means the excess of the amount of the tax required to be deposited over the amount, if any, thereof deposited on or before the date prescribed therefor.",
    "The Secretary may waive the penalty imposed by subsection (a) on a person’s inadvertent failure to deposit any employment tax if—",
    "such person meets the requirements referred to in section 7430(c)(4)(A)(ii),",
    "such failure—",
    "occurs during the first quarter that such person was required to deposit any employment tax; or",
    "if such person is required to change the frequency of deposits of any employment tax, relates to the first deposit to which such change applies, and",
    "the return of such tax was filed on or before the due date.",
    "For purposes of this subsection, the term “employment taxes” means the taxes imposed by subtitle C.",
    "The Secretary may abate the penalty imposed by subsection (a) with respect to the first time a depositor is required to make a deposit if the amount required to be deposited is inadvertently sent to the Secretary instead of to the appropriate government depository.",
    "A deposit made under this section shall be applied to the most recent period or periods within the specified tax period to which the deposit relates, unless the person making such deposit designates a different period or periods to which such deposit is to be applied.",
    "A person may make a designation under paragraph (1) only during the 90-day period beginning on the date of a notice that a penalty under subsection (a) has been imposed for the specified tax period to which the deposit relates."]
  -- US:6672
  | .responsibleCharge =>
    ["Any person required to collect, truthfully account for, and pay over any tax imposed by this title who willfully fails to collect such tax, or truthfully account for and pay over such tax, or willfully attempts in any manner to evade or defeat any such tax or the payment thereof, shall, in addition to other penalties provided by law, be liable to a penalty equal to the total amount of the tax evaded, or not collected, or not accounted for and paid over. No penalty shall be imposed under section 6653 or part II of subchapter A of chapter 68 for any offense to which this section is applicable.",
    "No penalty shall be imposed under subsection (a) unless the Secretary notifies the taxpayer in writing by mail to an address as determined under section 6212(b) or in person that the taxpayer shall be subject to an assessment of such penalty.",
    "The mailing of the notice described in paragraph (1) (or, in the case of such a notice delivered in person, such delivery) shall precede any notice and demand of any penalty under subsection (a) by at least 60 days.",
    "If a notice described in paragraph (1) with respect to any penalty is mailed or delivered in person before the expiration of the period provided by section 6501 for the assessment of such penalty (determined without regard to this paragraph), the period provided by such section for the assessment of such penalty shall not expire before the later of—",
    "the date 90 days after the date on which such notice was mailed or delivered in person, or",
    "if there is a timely protest of the proposed assessment, the date 30 days after the Secretary makes a final administrative determination with respect to such protest.",
    "This subsection shall not apply if the Secretary finds that the collection of the penalty is in jeopardy.",
    "If, within 30 days after the day on which notice and demand of any penalty under subsection (a) is made against any person, such person—",
    "pays an amount which is not less than the minimum amount required to commence a proceeding in court with respect to his liability for such penalty,",
    "files a claim for refund of the amount so paid, and",
    "furnishes a bond which meets the requirements of paragraph (3),",
    "no levy or proceeding in court for the collection of the remainder of such penalty shall be made, begun, or prosecuted until a final resolution of a proceeding begun as provided in paragraph (2). Notwithstanding the provisions of section 7421(a), the beginning of such proceeding or levy during the time such prohibition is in force may be enjoined by a proceeding in the proper court. Nothing in this paragraph shall be construed to prohibit any counterclaim for the remainder of such penalty in a proceeding begun as provided in paragraph (2).",
    "If, within 30 days after the day on which his claim for refund with respect to any penalty under subsection (a) is denied, the person described in paragraph (1) fails to begin a proceeding in the appropriate United States district court (or in the Court of Federal Claims) for the determination of his liability for such penalty, paragraph (1) shall cease to apply with respect to such penalty, effective on the day following the close of the 30-day period referred to in this paragraph.",
    "The bond referred to in paragraph (1) shall be in such form and with such sureties as the Secretary may by regulations prescribe and shall be in an amount equal to 1½ times the amount of excess of the penalty assessed over the payment described in paragraph (1).",
    "The running of the period of limitations provided in section 6502 on the collection by levy or by a proceeding in court in respect of any penalty described in paragraph (1) shall be suspended for the period during which the Secretary is prohibited from collecting by levy or a proceeding in court.",
    "If the Secretary makes a finding that the collection of the penalty is in jeopardy, nothing in this subsection shall prevent the immediate collection of such penalty.",
    "If more than 1 person is liable for the penalty under subsection (a) with respect to any tax, each person who paid such penalty shall be entitled to recover from other persons who are liable for such penalty an amount equal to the excess of the amount paid by such person over such person’s proportionate share of the penalty. Any claim for such a recovery may be made only in a proceeding which is separate from, and is not joined or consolidated with—",
    "an action for collection of such penalty brought by the United States, or",
    "a proceeding in which the United States files a counterclaim or third-party complaint for the collection of such penalty.",
    "No penalty shall be imposed by subsection (a) on any unpaid, volunteer member of any board of trustees or directors of an organization exempt from tax under subtitle A if such member—",
    "is solely serving in an honorary capacity,",
    "does not participate in the day-to-day or financial operations of the organization, and",
    "does not have actual knowledge of the failure on which such penalty is imposed.",
    "The preceding sentence shall not apply if it results in no person being liable for the penalty imposed by subsection (a)."]
  -- US:6601
  | .underpaymentClock =>
    ["If any amount of tax imposed by this title (whether required to be shown on a return, or to be paid by stamp or by some other method) is not paid on or before the last date prescribed for payment, interest on such amount at the underpayment rate established under section 6621 shall be paid for the period from such last date to the date paid.",
    "For purposes of this section, the last date prescribed for payment of the tax shall be determined under chapter 62 with the application of the following rules:",
    "The last date prescribed for payment shall be determined without regard to any extension of time for payment or any installment agreement entered into under section 6159.",
    "The last date prescribed for payment shall be determined without regard to any notice and demand for payment issued, by reason of jeopardy (as provided in chapter 70), prior to the last date otherwise prescribed for such payment.",
    "In the case of the tax imposed by section 531 for any taxable year, the last date prescribed for payment shall be deemed to be the due date (without regard to extensions) for the return of tax imposed by subtitle A for such taxable year.",
    "In the case of taxes payable by stamp and in all other cases in which the last date for payment is not otherwise prescribed, the last date for payment shall be deemed to be the date the liability for tax arises (and in no event shall be later than the date notice and demand for the tax is made by the Secretary).",
    "In the case of a deficiency as defined in section 6211 (relating to income, estate, gift, and certain excise taxes), if a waiver of restrictions under section 6213(d) on the assessment of such deficiency has been filed, and if notice and demand by the Secretary for payment of such deficiency is not made within 30 days after the filing of such waiver, interest shall not be imposed on such deficiency for the period beginning immediately after such 30th day and ending with the date of notice and demand and interest shall not be imposed during such period on any interest with respect to such deficiency for any prior period.",
    "If the amount of any tax imposed by subtitle A is reduced by reason of a carryback of a net operating loss or net capital loss, such reduction in tax shall not affect the computation of interest under this section for the period ending with the filing date for the taxable year in which the net operating loss or net capital loss arises.",
    "If any credit allowed for any taxable year is increased by reason of a carryback of tax paid or accrued to foreign countries or possessions of the United States, such increase shall not affect the computation of interest under this section for the period ending with the filing date for the taxable year in which such taxes were in fact paid or accrued, or, with respect to any portion of such credit carryback from a taxable year attributable to a net operating loss carryback or a capital loss carryback from a subsequent taxable year, such increase shall not affect the computation of interest under this section for the period ending with the filing date for such subsequent taxable year.",
    "If any credit allowed for any taxable year is increased by reason of a credit carryback, such increase shall not affect the computation of interest under this section for the period ending with the filing date for the taxable year in which the credit carryback arises, or, with respect to any portion of a credit carryback from a taxable year attributable to a net operating loss carryback, capital loss carryback, or other credit carryback from a subsequent taxable year, such increase shall not affect the computation of interest under this section for the period ending with the filing date for such subsequent taxable year.",
    "For purposes of this paragraph, the term “credit carryback” has the meaning given such term by section 6511(d)(4)(C).",
    "For purposes of this subsection, the term “filing date” has the meaning given to such term by section 6611(f)(4)(A).",
    "Except as otherwise provided in this title—",
    "Interest prescribed under this section on any tax shall be paid upon notice and demand, and shall be assessed, collected, and paid in the same manner as taxes. Any reference to this title (except subchapter B of chapter 63, relating to deficiency procedures) to any tax imposed by this title shall be deemed also to refer to interest imposed by this section on such tax.",
    "Interest shall be imposed under subsection (a) in respect of any assessable penalty, additional amount, or addition to the tax (other than an addition to tax imposed under section 6651(a)(1) or 6653 or under part II of subchapter A of chapter 68) only if such assessable penalty, additional amount, or addition to the tax is not paid within 21 calendar days from the date of notice and demand therefor (10 business days if the amount for which such notice and demand is made equals or exceeds $100,000), and in such case interest shall be imposed only for the period from the date of the notice and demand to the date of payment.",
    "Interest shall be imposed under this section with respect to any addition to tax imposed by section 6651(a)(1) or 6653 or under part II of subchapter A of chapter 68 for the period which—",
    "begins on the date on which the return of the tax with respect to which such addition to tax is imposed is required to be filed (including any extensions), and",
    "ends on the date of payment of such addition to tax.",
    "If notice and demand is made for payment of any amount and if such amount is paid within 21 calendar days (10 business days if the amount for which such notice and demand is made equals or exceeds $100,000) after the date of such notice and demand, interest under this section on the amount so paid shall not be imposed for the period after the date of such notice and demand.",
    "If any portion of a tax is satisfied by credit of an overpayment, then no interest shall be imposed under this section on the portion of the tax so satisfied for any period during which, if the credit had not been made, interest would have been allowable with respect to such overpayment. The preceding sentence shall not apply to the extent that section 6621(d) applies.",
    "Interest prescribed under this section on any tax may be assessed and collected at any time during the period within which the tax to which such interest relates may be collected.",
    "This section shall not apply to any failure to pay any estimated tax required to be paid by section 6654 or 6655.",
    "This section shall not apply to any failure to make a payment of tax imposed by section 3301 for a calendar quarter or other period within a taxable year required under authority of section 6157.",
    "If the time for payment of an amount of tax imposed by chapter 11 is extended as provided in section 6166, then in lieu of the annual rate provided by subsection (a)—",
    "interest on the 2-percent portion of such amount shall be paid at the rate of 2 percent, and",
    "interest on so much of such amount as exceeds the 2-percent portion shall be paid at a rate equal to 45 percent of the annual rate provided by subsection (a).",
    "For purposes of this subsection, the amount of any deficiency which is prorated to installments payable under section 6166 shall be treated as an amount of tax payable in installments under such section.",
    "For purposes of this subsection, the term “2-percent portion” means the lesser of—",
    "the amount of the tentative tax which would be determined under the rate schedule set forth in section 2001(c) if the amount with respect to which such tentative tax is to be computed were the sum of $1,000,000 and the applicable exclusion amount in effect under section 2010(c), reduced by",
    "the applicable credit amount in effect under section 2010(c), or",
    "the amount of the tax imposed by chapter 11 which is extended as provided in section 6166.",
    "In the case of estates of decedents dying in a calendar year after 1998, the $1,000,000 amount contained in paragraph (2)(A) shall be increased by an amount equal to—",
    "$1,000,000, multiplied by",
    "the cost-of-living adjustment determined under section 1(f)(3) for such calendar year by substituting “calendar year 1997” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
    "If any amount as adjusted under the preceding sentence is not a multiple of $10,000, such amount shall be rounded to the next lowest multiple of $10,000.",
    "If the amount of tax imposed by chapter 11 which is extended as provided in section 6166 exceeds the 2-percent portion, any payment of a portion of such amount shall, for purposes of computing interest for periods after such payment, be treated as reducing the 2-percent portion by an amount which bears the same ratio to the amount of such payment as the amount of the 2-percent portion (determined without regard to this paragraph) bears to the amount of the tax which is extended as provided in section 6166.",
    "For provisions prohibiting interest on certain adjustments in tax, see section 6205(a)."]
  -- US:6611
  | .overpaymentClock =>
    ["Interest shall be allowed and paid upon any overpayment in respect of any internal revenue tax at the overpayment rate established under section 6621.",
    "Such interest shall be allowed and paid as follows:",
    "In the case of a credit, from the date of the overpayment to the due date of the amount against which the credit is taken.",
    "In the case of a refund, from the date of the overpayment to a date (to be determined by the Secretary) preceding the date of the refund check by not more than 30 days, whether or not such refund check is accepted by the taxpayer after tender of such check to the taxpayer. The acceptance of such check shall be without prejudice to any right of the taxpayer to claim any additional overpayment and interest thereon.",
    "Notwithstanding paragraph (1) or (2) in the case of a return of tax which is filed after the last date prescribed for filing such return (determined with regard to extensions), no interest shall be allowed or paid for any day before the date on which the return is filed.",
    "",
    "The provisions of section 6513 (except the provisions of subsection (c) thereof, applicable in determining the date of payment of tax for purposes of determining the period of limitation on credit or refund, shall be applicable in determining the date of payment for purposes of subsection (a).",
    "If any overpayment of tax imposed by this title is refunded within 45 days after the last day prescribed for filing the return of such tax (determined without regard to any extension of time for filing the return) or, in the case of a return filed after such last date, is refunded within 45 days after the date the return is filed, no interest shall be allowed under subsection (a) on such overpayment.",
    "If—",
    "the taxpayer files a claim for a credit or refund for any overpayment of tax imposed by this title, and",
    "such overpayment is refunded within 45 days after such claim is filed,",
    "no interest shall be allowed on such overpayment from the date the claim is filed until the day the refund is made.",
    "If an adjustment initiated by the Secretary, results in a refund or credit of an overpayment, interest on such overpayment shall be computed by subtracting 45 days from the number of days interest would otherwise be allowed with respect to such overpayment.",
    "In the case of any overpayment resulting from tax deducted and withheld under chapter 3 or 4, paragraphs (1), (2), and (3) shall be applied by substituting “180 days” for “45 days” each place it appears.",
    "For purposes of subsection (a), if any overpayment of tax imposed by subtitle A results from a carryback of a net operating loss or net capital loss, such overpayment shall be deemed not to have been made prior to the filing date for the taxable year in which such net operating loss or net capital loss arises.",
    "For purposes of subsection (a), if any overpayment of tax imposed by subtitle A results from a carryback of tax paid or accrued to foreign countries or possessions of the United States, such overpayment shall be deemed not to have been made before the filing date for the taxable year in which such taxes were in fact paid or accrued, or, with respect to any portion of such credit carryback from a taxable year attributable to a net operating loss carryback or a capital loss carryback from a subsequent taxable year, such overpayment shall be deemed not to have been made before the filing date for such subsequent taxable year.",
    "For purposes of subsection (a), if any overpayment of tax imposed by subtitle A results from a credit carryback, such overpayment shall be deemed not to have been made before the filing date for the taxable year in which such credit carryback arises, or, with respect to any portion of a credit carryback from a taxable year attributable to a net operating loss carryback, capital loss carryback, or other credit carryback from a subsequent taxable year, such overpayment shall be deemed not to have been made before the filing date for such subsequent taxable year.",
    "For purposes of this paragraph, the term “credit carryback” has the meaning given such term by section 6511(d)(4)(C).",
    "For purposes of this subsection, the term “filing date” means the last date prescribed for filing the return of tax imposed by subtitle A for the taxable year (determined without regard to extensions).",
    "For purposes of subsection (e)—",
    "any overpayment described in paragraph (1), (2), or (3) shall be treated as an overpayment for the loss year,",
    "such subsection shall be applied with respect to such overpayment by treating the return for the loss year as not filed before claim for such overpayment is filed.",
    "For purposes of this subparagraph, the term “loss year” means—",
    "in the case of a carryback of a net operating loss or net capital loss, the taxable year in which such loss arises,",
    "in the case of a carryback of taxes paid or accrued to foreign countries or possessions of the United States, the taxable year in which such taxes were in fact paid or accrued (or, with respect to any portion of such carryback from a taxable year attributable to a net operating loss carryback or a capital loss carryback from a subsequent taxable year, such subsequent taxable year), and",
    "in the case of a credit carryback (as defined in paragraph (3)(B)), the taxable year in which such credit carryback arises (or, with respect to any portion of a credit carryback from a taxable year attributable to a net operating loss carryback, a capital loss carryback, or other credit carryback from a subsequent taxable year, such subsequent taxable year).",
    "For purposes of subparagraph (B)(i)(II), if a taxpayer—",
    "files a claim for refund of any overpayment described in paragraph (1), (2), or (3) with respect to the taxable year to which a loss or credit is carried back, and",
    "subsequently files an application under section 6411(a) with respect to such overpayment,",
    "then the claim for overpayment shall be treated as having been filed on the date the application under section 6411(a) was filed.",
    "For purposes of subsections (b)(3) and (e), a return shall not be treated as filed until it is filed in processible form.",
    "For purposes of paragraph (1), a return is in a processible form if—",
    "such return is filed on a permitted form, and",
    "such return contains—",
    "the taxpayer’s name, address, and identifying number and the required signature, and",
    "sufficient required information (whether on the return or on required attachments) to permit the mathematical verification of tax liability shown on the return.",
    "For prohibition of administrative review, see section 6406."]
  -- US:6612
  | .interestReferences =>
    ["For interest on judgments for overpayments, see 28 U.S.C. 2411(a) .",
    "For provisions prohibiting interest on certain adjustments in tax, see section 6413(a).",
    "For other restrictions on interest, see sections 2014(e) (relating to refunds attributable to foreign tax credits), 6412 (relating to floor stock refunds), 6413(d) (relating to taxes under the Federal Unemployment Tax Act), 6416 (relating to certain taxes on sales and services), 6419 (relating to the excise tax on wagering), 6420 (relating to payments in the case of gasoline used on the farm for farming purposes), and 6421 (relating to payments in the case of gasoline used for certain nonhighway purposes or by local transit systems)."]
  -- US:6621
  | .quarterlyRates =>
    ["The overpayment rate established under this section shall be the sum of—",
    "the Federal short-term rate determined under subsection (b), plus",
    "3 percentage points (2 percentage points in the case of a corporation).",
    "To the extent that an overpayment of tax by a corporation for any taxable period (as defined in subsection (c)(3), applied by substituting “overpayment” for “underpayment”) exceeds $10,000, subparagraph (B) shall be applied by substituting “0.5 percentage point” for “2 percentage points”.",
    "The underpayment rate established under this section shall be the sum of—",
    "the Federal short-term rate determined under subsection (b), plus",
    "3 percentage points.",
    "For purposes of this section—",
    "The Secretary shall determine the Federal short-term rate for the first month in each calendar quarter.",
    "Except as provided in subparagraph (B), the Federal short-term rate determined under paragraph (1) for any month shall apply during the first calendar quarter beginning after such month.",
    "In determining the addition to tax under section 6654 for failure to pay estimated tax for any taxable year, the Federal short-term rate which applies during the 3rd month following such taxable year shall also apply during the first 15 days of the 4th month following such taxable year.",
    "The Federal short-term rate for any month shall be the Federal short-term rate determined during such month by the Secretary in accordance with section 1274(d). Any such rate shall be rounded to the nearest full percent (or, if a multiple of ½ of 1 percent, such rate shall be increased to the next highest full percent).",
    "For purposes of determining the amount of interest payable under section 6601 on any large corporate underpayment for periods after the applicable date, paragraph (2) of subsection (a) shall be applied by substituting “5 percentage points” for “3 percentage points”.",
    "For purposes of this subsection—",
    "The applicable date is the 30th day after the earlier of—",
    "the date on which the 1st letter of proposed deficiency which allows the taxpayer an opportunity for administrative review in the Internal Revenue Service Independent Office of Appeals is sent, or",
    "the date on which the deficiency notice under section 6212 is sent.",
    "The preceding sentence shall be applied without regard to any such letter or notice which is withdrawn by the Secretary.",
    "In the case of any underpayment of any tax imposed by this title to which the deficiency procedures do not apply, subparagraph (A) shall be applied by taking into account any letter or notice provided by the Secretary which notifies the taxpayer of the assessment or proposed assessment of the tax.",
    "For purposes of subparagraph (A), a letter or notice shall be disregarded if, during the 30-day period beginning on the day on which it was sent, the taxpayer makes a payment equal to the amount shown as due in such letter or notice, as the case may be.",
    "For purposes of this paragraph, any letter or notice shall be disregarded if the amount of the deficiency or proposed deficiency (or the assessment or proposed assessment) set forth in such letter or notice is not greater than $100,000 (determined by not taking into account any interest, penalties, or additions to tax).",
    "For purposes of this subsection—",
    "The term “large corporate underpayment” means any underpayment of a tax by a C corporation for any taxable period if the amount of such underpayment for such period exceeds $100,000.",
    "For purposes of subparagraph (A), the term “taxable period” means—",
    "in the case of any tax imposed by subtitle A, the taxable year, or",
    "in the case of any other tax, the period to which the underpayment relates.",
    "To the extent that, for any period, interest is payable under subchapter A and allowable under subchapter B on equivalent underpayments and overpayments by the same taxpayer of tax imposed by this title, the net rate of interest under this section on such amounts shall be zero for such period."]
  -- US:6622
  | .dailyCompounding =>
    ["In computing the amount of any interest required to be paid under this title or sections 1961(c)(1) or 2411 of title 28, United States Code, by the Secretary or by the taxpayer, or any other amount determined by reference to such amount of interest, such interest and such amount shall be compounded daily.",
    "Subsection (a) shall not apply for purposes of computing the amount of any addition to tax under section 6654 or 6655."]
  -- US:6603
  | .cashTaxReserve =>
    ["A taxpayer may make a cash deposit with the Secretary which may be used by the Secretary to pay any tax imposed under subtitle A or B or chapter 41, 42, 43, or 44 which has not been assessed at the time of the deposit. Such a deposit shall be made in such manner as the Secretary shall prescribe.",
    "To the extent that such deposit is used by the Secretary to pay tax, for purposes of section 6601 (relating to interest on underpayments), the tax shall be treated as paid when the deposit is made.",
    "Except in a case where the Secretary determines that collection of tax is in jeopardy, the Secretary shall return to the taxpayer any amount of the deposit (to the extent not used for a payment of tax) which the taxpayer requests in writing.",
    "For purposes of section 6611 (relating to interest on overpayments), except as provided in paragraph (4), a deposit which is returned to a taxpayer shall be treated as a payment of tax for any period to the extent (and only to the extent) attributable to a disputable tax for such period. Under regulations prescribed by the Secretary, rules similar to the rules of section 6611(b)(2) shall apply.",
    "For purposes of this section, the term “disputable tax” means the amount of tax specified at the time of the deposit as the taxpayer’s reasonable estimate of the maximum amount of any tax attributable to disputable items.",
    "In the case of a taxpayer who has been issued a 30-day letter, the maximum amount of tax under subparagraph (A) shall not be less than the amount of the proposed deficiency specified in such letter.",
    "For purposes of paragraph (2)—",
    "The term “disputable item” means any item of income, gain, loss, deduction, or credit if the taxpayer—",
    "has a reasonable basis for its treatment of such item, and",
    "reasonably believes that the Secretary also has a reasonable basis for disallowing the taxpayer’s treatment of such item.",
    "The term “30-day letter” means the first letter of proposed deficiency which allows the taxpayer an opportunity for administrative review in the Internal Revenue Service Independent Office of Appeals.",
    "The rate of interest under this subsection shall be the Federal short-term rate determined under section 6621(b), compounded daily.",
    "Except as otherwise provided by the taxpayer, deposits shall be treated as used for the payment of tax in the order deposited.",
    "Deposits shall be treated as returned to the taxpayer on a last-in, first-out basis."]
  -- US:6501
  | .yearsToAssess =>
    ["Except as otherwise provided in this section, the amount of any tax imposed by this title shall be assessed within 3 years after the return was filed (whether or not such return was filed on or after the date prescribed) or, if the tax is payable by stamp, at any time after such tax became due and before the expiration of 3 years after the date on which any part of such tax was paid, and no proceeding in court without assessment for the collection of such tax shall be begun after the expiration of such period. For purposes of this chapter, the term “return” means the return required to be filed by the taxpayer (and does not include a return of any person from whom the taxpayer has received an item of income, gain, loss, deduction, or credit).",
    "For purposes of this section, a return of tax imposed by this title, except tax imposed by chapter 3, 4, 21, or 24, filed before the last day prescribed by law or by regulations promulgated pursuant to law for the filing thereof, shall be considered as filed on such last day.",
    "For purposes of this section, if a return of tax imposed by chapter 3, 4, 21, or 24 for any period ending with or within a calendar year is filed before April 15 of the succeeding calendar year, such return shall be considered filed on April 15 of such calendar year.",
    "Notwithstanding the provisions of paragraph (2) of section 6020(b), the execution of a return by the Secretary pursuant to the authority conferred by such section shall not start the running of the period of limitations on assessment and collection.",
    "For purposes of this section, the filing of a return for a specified period on which an entry has been made with respect to a tax imposed under a provision of subtitle D (including a return on which an entry has been made showing no liability for such tax for such period) shall constitute the filing of a return of all amounts of such tax which, if properly paid, would be required to be reported on such return for such period.",
    "In the case of a false or fraudulent return with the intent to evade tax, the tax may be assessed, or a proceeding in court for collection of such tax may be begun without assessment, at any time.",
    "In case of a willful attempt in any manner to defeat or evade tax imposed by this title (other than tax imposed by subtitle A or B), the tax may be assessed, or a proceeding in court for the collection of such tax may be begun without assessment, at any time.",
    "In the case of failure to file a return, the tax may be assessed, or a proceeding in court for the collection of such tax may be begun without assessment, at any time.",
    "Where, before the expiration of the time prescribed for the assessment of any tax imposed by this title, except the estate tax provided in chapter 11, both the Secretary and the taxpayer have consented in writing to its assessment after such time, the tax may be assessed at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon.",
    "The Secretary shall notify the taxpayer of the taxpayer’s right to refuse to extend the period of limitations, or to limit such extension to particular issues or to a particular period of time, on each occasion when the taxpayer is requested to provide such consent.",
    "For special rules applicable in cases where the adjustment of certain taxes allowed as a credit against income taxes or estate taxes results in additional tax, see section 905(c) (relating to the foreign tax credit for income tax purposes) and section 2016 (relating to taxes of foreign countries, States, etc., claimed as credit against estate taxes).",
    "In the case of a tax on termination of private foundation status under section 507, such tax may be assessed, or a proceeding in court for the collection of such tax may be begun without assessment, at any time.",
    "Where, within the 60-day period ending on the day on which the time prescribed in this section for the assessment of any tax imposed by subtitle A for any taxable year would otherwise expire, the Secretary receives a written document signed by the taxpayer showing that the taxpayer owes an additional amount of such tax for such taxable year, the period for the assessment of such additional amount shall not expire before the day 60 days after the day on which the Secretary receives such document.",
    "In the case of any information which is required to be reported to the Secretary pursuant to an election under section 1295(b) or under section 1298(f), 6038, 6038A, 6038B, 6038D, 6046, 6046A, or 6048, the time for assessment of any tax imposed by this title with respect to any tax return, event, or period to which such information relates shall not expire before the date which is 3 years after the date on which the Secretary is furnished the information required to be reported under such section.",
    "If the failure to furnish the information referred to in subparagraph (A) is due to reasonable cause and not willful neglect, subparagraph (A) shall apply only to the item or items related to such failure.",
    "If any gift of property the value of which (or any increase in taxable gifts required under section 2701(d) which) is required to be shown on a return of tax imposed by chapter 12 (without regard to section 2503(b)), and is not shown on such return, any tax imposed by chapter 12 on such gift may be assessed, or a proceeding in court for the collection of such tax may be begun without assessment, at any time. The preceding sentence shall not apply to any item which is disclosed in such return, or in a statement attached to the return, in a manner adequate to apprise the Secretary of the nature of such item.",
    "If a taxpayer fails to include on any return or statement for any taxable year any information with respect to a listed transaction (as defined in section 6707A(c)(2)) which is required under section 6011 to be included with such return or statement, the time for assessment of any tax imposed by this title with respect to such transaction shall not expire before the date which is 1 year after the earlier of—",
    "the date on which the Secretary is furnished the information so required, or",
    "the date that a material advisor meets the requirements of section 6112 with respect to a request by the Secretary under section 6112(b) relating to such transaction with respect to such taxpayer.",
    "In the case of any amount described in section 6201(a)(4), such amount may be assessed, or a proceeding in court for the collection of such amount may be begun without assessment, at any time.",
    "In the case of any partnership adjustment determined under subchapter C of chapter 63, the period for assessment of any tax imposed under chapter 2 or 2A which is attributable to such adjustment shall not expire before the date that is 1 year after—",
    "in the case of an adjustment pursuant to the decision of a court in a proceeding brought under section 6234, such decision becomes final, or",
    "in any other case, 90 days after the date on which the notice of the final partnership adjustment is mailed under section 6231.",
    "Except as otherwise provided in subsection (c), (e), or (f), in the case of any tax (other than the tax imposed by chapter 11 of subtitle B, relating to estate taxes) for which return is required in the case of a decedent, or by his estate during the period of administration, or by a corporation, the tax shall be assessed, and any proceeding in court without assessment for the collection of such tax shall be begun, within 18 months after written request therefor (filed after the return is made and filed in such manner and such form as may be prescribed by regulations of the Secretary) by the executor, administrator, or other fiduciary representing the estate of such decedent, or by the corporation, but not after the expiration of 3 years after the return was filed. This subsection shall not apply in the case of a corporation unless—",
    "such written request notifies the Secretary that the corporation contemplates dissolution at or before the expiration of such 18-month period, (B) the dissolution is in good faith begun before the expiration of such 18-month period, and (C) the dissolution is completed;",
    "such written request notifies the Secretary that a dissolution has in good faith been begun, and (B) the dissolution is completed; or",
    "a dissolution has been completed at the time such written request is made.",
    "Except as otherwise provided in subsection (c)—",
    "In the case of any tax imposed by subtitle A—",
    "If the taxpayer omits from gross income an amount properly includible therein and—",
    "such amount is in excess of 25 percent of the amount of gross income stated in the return, or",
    "such amount—",
    "is attributable to one or more assets with respect to which information is required to be reported under section 6038D (or would be so required if such section were applied without regard to the dollar threshold specified in subsection (a) thereof and without regard to any exceptions provided pursuant to subsection (h)(1) thereof), and",
    "is in excess of $5,000,",
    "the tax may be assessed, or a proceeding in court for collection of such tax may be begun without assessment, at any time within 6 years after the return was filed.",
    "For purposes of subparagraph (A)—",
    "In the case of a trade or business, the term “gross income” means the total of the amounts received or accrued from the sale of goods or services (if such amounts are required to be shown on the return) prior to diminution by the cost of such sales or services;",
    "An understatement of gross income by reason of an overstatement of unrecovered cost or other basis is an omission from gross income; and",
    "In determining the amount omitted from gross income (other than in the case of an overstatement of unrecovered cost or other basis), there shall not be taken into account any amount which is omitted from gross income stated in the return if such amount is disclosed in the return, or in a statement attached to the return, in a manner adequate to apprise the Secretary of the nature and amount of such item.",
    "If the taxpayer omits from gross income an amount properly includible therein under section 951(a), the tax may be assessed, or a proceeding in court for the collection of such tax may be done without assessing, at any time within 6 years after the return was filed.",
    "In the case of a return of estate tax under chapter 11 or a return of gift tax under chapter 12, if the taxpayer omits from the gross estate or from the total amount of the gifts made during the period for which the return was filed items includible in such gross estate or such total gifts, as the case may be, as exceed in amount 25 percent of the gross estate stated in the return or the total amount of gifts stated in the return, the tax may be assessed, or a proceeding in court for the collection of such tax may be begun without assessment, at any time within 6 years after the return was filed. In determining the items omitted from the gross estate or the total gifts, there shall not be taken into account any item which is omitted from the gross estate or from the total gifts stated in the return if such item is disclosed in the return, or in a statement attached to the return, in a manner adequate to apprise the Secretary of the nature and amount of such item.",
    "In the case of a return of a tax imposed under a provision of subtitle D, if the return omits an amount of such tax properly includible thereon which exceeds 25 percent of the amount of such tax reported thereon, the tax may be assessed, or a proceeding in court for the collection of such tax may be begun without assessment, at any time within 6 years after the return is filed. In determining the amount of tax omitted on a return, there shall not be taken into account any amount of tax imposed by chapter 41, 42, 43, or 44 which is omitted from the return if the transaction giving rise to such tax is disclosed in the return, or in a statement attached to the return, in a manner adequate to apprise the Secretary of the existence and nature of such item.",
    "If a corporation which is a personal holding company for any taxable year fails to file with its return under chapter 1 for such year a schedule setting forth—",
    "the items of gross income and adjusted ordinary gross income, described in section 543, received by the corporation during such year, and",
    "the names and addresses of the individuals who owned, within the meaning of section 544 (relating to rules for determining stock ownership), at any time during the last half of such year more than 50 percent in value of the outstanding capital stock of the corporation,",
    "the personal holding company tax for such year may be assessed, or a proceeding in court for the collection of such tax may be begun without assessment, at any time within 6 years after the return for such year was filed.",
    "If a taxpayer determines in good faith that it is a trust or partnership and files a return as such under subtitle A, and if such taxpayer is thereafter held to be a corporation for the taxable year for which the return is filed, such return shall be deemed the return of the corporation for purposes of this section.",
    "If a taxpayer determines in good faith that it is an exempt organization and files a return as such under section 6033, and if such taxpayer is thereafter held to be a taxable organization for the taxable year for which the return is filed, such return shall be deemed the return of the organization for purposes of this section.",
    "If a corporation determines in good faith that it is a DISC (as defined in section 992(a)) and files a return as such under section 6011(c)(2) and if such corporation is thereafter held to be a corporation which is not a DISC for the taxable year for which the return is filed, such return shall be deemed the return of a corporation which is not a DISC for purposes of this section.",
    "In the case of a deficiency attributable to the application to the taxpayer of a net operating loss carryback or a capital loss carryback (including deficiencies which may be assessed pursuant to the provisions of section 6213(b)(3)), such deficiency may be assessed at any time before the expiration of the period within which a deficiency for the taxable year of the net operating loss or net capital loss which results in such carryback may be assessed.",
    "In the case of a deficiency attributable to the application to the taxpayer of a carryback under section 904(c) (relating to carryback and carryover of excess foreign taxes) or under section 907(f) (relating to carryback and carryover of disallowed foreign oil and gas taxes), such deficiency may be assessed at any time before the expiration of one year after the expiration of the period within which a deficiency may be assessed for the taxable year of the excess taxes described in section 904(c) or 907(f) which result in such carryback.",
    "In the case of a deficiency attributable to the application to the taxpayer of a credit carryback (including deficiencies which may be assessed pursuant to the provisions of section 6213(b)(3)), such deficiency may be assessed at any time before the expiration of the period within which a deficiency for the taxable year of the unused credit which results in such carryback may be assessed, or with respect to any portion of a credit carryback from a taxable year attributable to a net operating loss carryback, capital loss carryback, or other credit carryback from a subsequent taxable year, at any time before the expiration of the period within which a deficiency for such subsequent taxable year may be assessed.",
    "For purposes of this subsection, the term “credit carryback” has the meaning given such term by section 6511(d)(4)(C).",
    "In a case where an amount has been applied, credited, or refunded under section 6411 (relating to tentative carryback and refund adjustments) by reason of a net operating loss carryback, a capital loss carryback, or a credit carryback (as defined in section 6511(d)(4)(C)) to a prior taxable year, the period described in subsection (a) of this section for assessing a deficiency for such prior taxable year shall be extended to include the period described in subsection (h) or (j), whichever is applicable; except that the amount which may be assessed solely by reason of this subsection shall not exceed the amount so applied, credited, or refunded under section 6411, reduced by any amount which may be assessed solely by reason of subsection (h) or (j), as the case may be.",
    "For purposes of any tax imposed by section 4912, by chapter 42 (other than section 4940), or by section 4975, the return referred to in this section shall be the return filed by the private foundation, plan, trust, or other organization (as the case may be) for the year in which the act (or failure to act) giving rise to liability for such tax occurred. For purposes of section 4940, such return is the return filed by the private foundation for the taxable year for which the tax is imposed.",
    "In the case of a deficiency of tax of a private foundation making a contribution in the manner provided in section 4942(g)(3) (relating to certain contributions to section 501(c)(3) organizations) attributable to the failure of a section 501(c)(3) organization to make the distribution prescribed by section 4942(g)(3), such deficiency may be assessed at any time before the expiration of one year after the expiration of the period within which a deficiency may be assessed for the taxable year with respect to which the contribution was made.",
    "In the case of a deficiency attributable to the failure of an amount set aside by a private foundation for a specific project to be treated as a qualifying distribution under the provisions of section 4942(g)(2)(B)(ii), such deficiency may be assessed at any time before the expiration of 2 years after the expiration of the period within which a deficiency may be assessed for the taxable year to which the amount set aside relates.",
    "For purposes of any tax imposed by section 4973 or 4974 in connection with an individual retirement plan, the return referred to in this section shall include the income tax return filed by the person on whom the tax under such section is imposed for the year in which the act (or failure to act) giving rise to the liability for such tax occurred.",
    "In the case of a person who is not required to file an income tax return for such year—",
    "the return referred to in this section shall be the income tax return that such person would have been required to file but for the fact that such person was not required to file such return, and",
    "the 3-year period referred to in subsection (a) with respect to the return shall be deemed to begin on the date by which the return would have been required to be filed (excluding any extension thereof).",
    "In any case in which the return with respect to a tax imposed by section 4973 is the individual’s income tax return for purposes of this section, subsection (a) shall be applied by substituting a 6-year period in lieu of the 3-year period otherwise referred to in such subsection.",
    "In the case of any tax imposed by section 4973 that is attributable to acquiring property for less than fair market value, subparagraph (A) shall not apply.",
    "The period for assessing a deficiency attributable to any election under section 30B(h)(9), 30C(e)(4), 30D(f)(6), 35(g)(11), 40(f), 43, 45B, 45C(d)(4), 45H(g), or 51(j) (or any revocation thereof) shall not expire before the date 1 year after the date on which the Secretary is notified of such election (or revocation).",
    "In the case of any assessable payment under section 4980H, the period for assessment shall expire at the end of the 6-year period beginning on the due date for filing the return under section 6056 (or, if later, the date such return was filed) for the calendar year with respect to which such payment is determined.",
    "In the case of a deficiency attributable to an error with respect to the determination under section 7701(a)(52) for any taxable year, such deficiency may be assessed at any time within 6 years after the return for such year was filed.",
    "For period of limitations for assessment and collection in the case of a joint income return filed after separate returns have been filed, see section 6013(b)(3) and (4)."]
  -- US:6502
  | .levyAfterAssessment =>
    ["Where the assessment of any tax imposed by this title has been made within the period of limitation properly applicable thereto, such tax may be collected by levy or by a proceeding in court, but only if the levy is made or the proceeding begun—",
    "within 10 years after the assessment of the tax, or",
    "if—",
    "there is an installment agreement between the taxpayer and the Secretary, prior to the date which is 90 days after the expiration of any period for collection agreed upon in writing by the Secretary and the taxpayer at the time the installment agreement was entered into; or",
    "there is a release of levy under section 6343 after such 10-year period, prior to the expiration of any period for collection agreed upon in writing by the Secretary and the taxpayer before such release.",
    "If a timely proceeding in court for the collection of a tax is commenced, the period during which such tax may be collected by levy shall be extended and shall not expire until the liability for the tax (or a judgment against the taxpayer arising from such liability) is satisfied or becomes unenforceable.",
    "The date on which a levy on property or rights to property is made shall be the date on which the notice of seizure provided in section 6335(a) is given."]
  -- US:6503
  | .collectionTolling =>
    ["The running of the period of limitations provided in section 6501 or 6502 on the making of assessments or the collection by levy or a proceeding in court, in respect of any deficiency as defined in section 6211 (relating to income, estate, gift and certain excise taxes), shall (after the mailing of a notice under section 6212(a)) be suspended for the period during which the Secretary is prohibited from making the assessment or from collecting by levy or a proceeding in court (and in any event, if a proceeding in respect of the deficiency is placed on the docket of the Tax Court, until the decision of the Tax Court becomes final), and for 60 days thereafter.",
    "If a notice under section 6212(a) in respect of a deficiency in tax imposed by subtitle A for any taxable year is mailed to a corporation, the suspension of the running of the period of limitations provided in paragraph (1) of this subsection shall apply in the case of corporations with which such corporation made a consolidated income tax return for such taxable year.",
    "The period of limitations on collection after assessment prescribed in section 6502 shall be suspended for the period the assets of the taxpayer are in the control or custody of the court in any proceeding before any court of the United States or of any State or of the District of Columbia, and for 6 months thereafter.",
    "The running of the period of limitations on collection after assessment prescribed in section 6502 shall be suspended for the period during which the taxpayer is outside the United States if such period of absence is for a continuous period of at least 6 months. If the preceding sentence applies and at the time of the taxpayer’s return to the United States the period of limitations on collection after assessment prescribed in section 6502 would expire before the expiration of 6 months from the date of his return, such period shall not expire before the expiration of such 6 months.",
    "The running of the period of limitation for collection of any tax imposed by chapter 11 shall be suspended for the period of any extension of time for payment granted under the provisions of section 6161(a)(2) or (b)(2) or under the provisions of section 6163 or 6166.",
    "The running of the period of limitations for collection of the tax attributable to a recovery of a foreign expropriation loss (within the meaning of section 6167(f)) shall be suspended for the period of any extension of time for payment under subsection (a) or (b) of section 6167.",
    "The running of the period under section 6502 shall be suspended for a period equal to the period from the date property (including money) of a third party is wrongfully seized or received by the Secretary to the date the Secretary returns property pursuant to section 6343(b) or the date on which a judgment secured pursuant to section 7426 with respect to such property becomes final, and for 30 days thereafter. The running of such period shall be suspended under this paragraph only with respect to the amount of such assessment equal to the amount of money or the value of specific property returned.",
    "In the case of any assessment for which a lien was made on any property, the running of the period under section 6502 shall be suspended for a period equal to the period beginning on the date any person becomes entitled to a certificate under section 6325(b)(4) with respect to such property and ending on the date which is 30 days after the earlier of—",
    "the earliest date on which the Secretary no longer holds any amount as a deposit or bond provided under section 6325(b)(4) by reason of such deposit or bond being used to satisfy the unpaid tax or being refunded or released; or",
    "the date that the judgment secured under section 7426(b)(5) becomes final.",
    "The running of such period shall be suspended under this paragraph only with respect to the amount of such assessment equal to the value of the interest of the United States in the property plus interest, penalties, additions to the tax, and additional amounts attributable thereto.",
    "The running of the periods of limitations provided in sections 6501 and 6502 on the making of assessments or the collection by levy or a proceeding in court in respect of any tax imposed by chapter 42 or section 507, 4971, or 4975 shall be suspended for any period described in section 507(g)(2) or during which the Secretary has extended the time for making correction under section 4963(e).",
    "The running of the period of limitations provided in section 6501 or 6502 on the making of assessments or collection shall, in a case under title 11 of the United States Code, be suspended for the period during which the Secretary is prohibited by reason of such case from making the assessment or from collecting and—",
    "for assessment, 60 days thereafter, and",
    "for collection, 6 months thereafter.",
    "The running of any period of limitations for collection of any amount of undistributed PFIC earnings tax liability (as defined in section 1294(b)) shall be suspended for the period of any extension of time under section 1294 for payment of such amount.",
    "If any designated summons is issued by the Secretary to a corporation (or to any other person to whom the corporation has transferred records) with respect to any return of tax by such corporation for a taxable year (or other period) for which such corporation is being examined under the coordinated industry case program (or any successor program) of the Internal Revenue Service, the running of any period of limitations provided in section 6501 on the assessment of such tax shall be suspended—",
    "during any judicial enforcement period—",
    "with respect to such summons, or",
    "with respect to any other summons which is issued during the 30-day period which begins on the date on which such designated summons is issued and which relates to the same return as such designated summons, and",
    "if the court in any proceeding referred to in paragraph (3) requires any compliance with a summons referred to in subparagraph (A), during the 120-day period beginning with the 1st day after the close of the suspension under subparagraph (A).",
    "If subparagraph (B) does not apply, such period shall in no event expire before the 60th day after the close of the suspension under subparagraph (A).",
    "For purposes of this subsection—",
    "The term “designated summons” means any summons issued for purposes of determining the amount of any tax imposed by this title if—",
    "the issuance of such summons is preceded by a review and written approval of such issuance by the Commissioner of the relevant operating division of the Internal Revenue Service and the Chief Counsel which—",
    "states facts clearly establishing that the Secretary has made reasonable requests for the information that is the subject of the summons, and",
    "is attached to such summons,",
    "such summons is issued at least 60 days before the day on which the period prescribed in section 6501 for the assessment of such tax expires (determined with regard to extensions), and",
    "such summons clearly states that it is a designated summons for purposes of this subsection.",
    "A summons which relates to any return shall not be treated as a designated summons if a prior summons which relates to such return was treated as a designated summons for purposes of this subsection.",
    "For purposes of this subsection, the term “judicial enforcement period” means, with respect to any summons, the period—",
    "which begins on the day on which a court proceeding with respect to such summons is brought, and",
    "which ends on the day on which there is a final resolution as to the summoned person’s response to such summons.",
    "In any court proceeding described in paragraph (3), the Secretary shall establish that reasonable requests were made for the information that is the subject of the summons.",
    "For suspension in case of—",
    "Deficiency dividends of a personal holding company, see section 547(f).",
    "Receiverships, see subchapter B of chapter 70.",
    "Claims against transferees and fiduciaries, see chapter 71.",
    "Tax return preparers, see section 6694(c)(3).",
    "Deficiency dividends in the case of a regulated investment company or a real estate investment trust, see section 860(h)."]
  -- US:6504
  | .assessmentCrossSections =>
    ["For limitation period in case of—",
    "Adjustments to accrued foreign taxes, see section 905(c).",
    "Change of treatment with respect to itemized deductions where taxpayer and his spouse make separate returns, see section 63(e)(3).",
    "Involuntary conversion of property, see section 1033(a)(2)(C) and (D).",
    "Application by fiduciary for discharge from personal liability for estate tax, see section 2204.",
    "Insolvent banks and trust companies, see section 7507.",
    "Service in a combat zone, etc., see section 7508.",
    "Claims against transferees and fiduciaries, see chapter 71.",
    "Assessments to recover excessive amounts paid under section 6420 (relating to gasoline used on farms), 6421 (relating to gasoline used for certain nonhighway purposes or by local transit systems), or 6427 (relating to fuels not used for taxable purposes) and assessments of civil penalties under section 6675 for excessive claims under section 6420, 6421, or 6427, see section 6206.",
    "Assessment and collection of interest, see section 6601(g).",
    "Assessment of civil penalties under section 6694 or 6695, see section 6696(d)(1)."]
  -- US:6511
  | .refundLimitUS =>
    ["Claim for credit or refund of an overpayment of any tax imposed by this title in respect of which tax the taxpayer is required to file a return shall be filed by the taxpayer within 3 years from the time the return was filed or 2 years from the time the tax was paid, whichever of such periods expires the later, or if no return was filed by the taxpayer, within 2 years from the time the tax was paid. Claim for credit or refund of an overpayment of any tax imposed by this title which is required to be paid by means of a stamp shall be filed by the taxpayer within 3 years from the time the tax was paid.",
    "No credit or refund shall be allowed or made after the expiration of the period of limitation prescribed in subsection (a) for the filing of a claim for credit or refund, unless a claim for credit or refund is filed by the taxpayer within such period.",
    "If the claim was filed by the taxpayer during the 3-year period prescribed in subsection (a), the amount of the credit or refund shall not exceed the portion of the tax paid within the period, immediately preceding the filing of the claim, equal to 3 years plus the period of any extension of time for filing the return. If the tax was required to be paid by means of a stamp, the amount of the credit or refund shall not exceed the portion of the tax paid within the 3 years immediately preceding the filing of the claim.",
    "If the claim was not filed within such 3-year period, the amount of the credit or refund shall not exceed the portion of the tax paid during the 2 years immediately preceding the filing of the claim.",
    "If no claim was filed, the credit or refund shall not exceed the amount which would be allowable under subparagraph (A) or (B), as the case may be, if claim was filed on the date the credit or refund is allowed.",
    "If an agreement under the provisions of section 6501(c)(4) extending the period for assessment of a tax imposed by this title is made within the period prescribed in subsection (a) for the filing of a claim for credit or refund—",
    "The period for filing claim for credit or refund or for making credit or refund if no claim is filed, provided in subsections (a) and (b)(1), shall not expire prior to 6 months after the expiration of the period within which an assessment may be made pursuant to the agreement or any extension thereof under section 6501(c)(4).",
    "If a claim is filed, or a credit or refund is allowed when no claim was filed, after the execution of the agreement and within 6 months after the expiration of the period within which an assessment may be made pursuant to the agreement or any extension thereof, the amount of the credit or refund shall not exceed the portion of the tax paid after the execution of the agreement and before the filing of the claim or the making of the credit or refund, as the case may be, plus the portion of the tax paid within the period which would be applicable under subsection (b)(2) if a claim had been filed on the date the agreement was executed.",
    "This subsection shall not apply in the case of a claim filed, or credit or refund allowed if no claim is filed, either—",
    "prior to the execution of the agreement or",
    "more than 6 months after the expiration of the period within which an assessment may be made pursuant to the agreement or any extension thereof.",
    "If the claim for credit or refund relates to an overpayment of tax imposed by subtitle A on account of—",
    "The deductibility by the taxpayer, under section 166 or section 832(c), of a debt as a debt which became worthless, or, under section 165(g), of a loss from worthlessness of a security, or",
    "The effect that the deductibility of a debt or loss described in subparagraph (A) has on the application to the taxpayer of a carryover,",
    "in lieu of the 3-year period of limitation prescribed in subsection (a), the period shall be 7 years from the date prescribed by law for filing the return for the year with respect to which the claim is made. If the claim for credit or refund relates to an overpayment on account of the effect that the deductibility of such a debt or loss has on the application to the taxpayer of a carryback, the period shall be either 7 years from the date prescribed by law for filing the return for the year of the net operating loss which results in such carryback or the period prescribed in paragraph (2) of this subsection, whichever expires the later. In the case of a claim described in this paragraph the amount of the credit or refund may exceed the portion of the tax paid within the period prescribed in subsection (b)(2) or (c), whichever is applicable, to the extent of the amount of the overpayment attributable to the deductibility of items described in this paragraph.",
    "If the claim for credit or refund relates to an overpayment attributable to a net operating loss carryback or a capital loss carryback, in lieu of the 3-year period of limitation prescribed in subsection (a), the period shall be that period which ends 3 years after the time prescribed by law for filing the return (including extensions thereof) for the taxable year of the net operating loss or net capital loss which results in such carryback, or the period prescribed in subsection (c) in respect of such taxable year, whichever expires later. In the case of such a claim, the amount of the credit or refund may exceed the portion of the tax paid within the period provided in subsection (b)(2) or (c), whichever is applicable, to the extent of the amount of the overpayment attributable to such carryback.",
    "If the allowance of a credit or refund of an overpayment of tax attributable to a net operating loss carryback or a capital loss carryback is otherwise prevented by the operation of any law or rule of law other than section 7122 (relating to compromises), such credit or refund may be allowed or made, if claim therefor is filed within the period provided in subparagraph (A) of this paragraph.",
    "If the allowance of an application, credit, or refund of a decrease in tax determined under section 6411(b) is otherwise prevented by the operation of any law or rule of law other than section 7122, such application, credit, or refund may be allowed or made if application for a tentative carryback adjustment is made within the period provided in section 6411(a).",
    "In the case of any such claim for credit or refund or any such application for a tentative carryback adjustment, the determination by any court, including the Tax Court, in any proceeding in which the decision of the court has become final, shall be conclusive except with respect to—",
    "the net operating loss deduction and the effect of such deduction, and",
    "the determination of a short-term capital loss and the effect of such short-term capital loss, to the extent that such deduction or short-term capital loss is affected by a carryback which was not an issue in such proceeding.",
    "If the claim for credit or refund relates to an overpayment attributable to any taxes paid or accrued to any foreign country or to any possession of the United States for which credit is allowed against the tax imposed by subtitle A in accordance with the provisions of section 901 or the provisions of any treaty to which the United States is a party, in lieu of the 3-year period of limitation prescribed in subsection (a), the period shall be 10 years from the date prescribed by law for filing the return for the year in which such taxes were actually paid or accrued.",
    "In the case of a claim described in subparagraph (A), the amount of the credit or refund may exceed the portion of the tax paid within the period provided in subsection (b) or (c), whichever is applicable, to the extent of the amount of the overpayment attributable to the allowance of a credit for the taxes described in subparagraph (A).",
    "If the claim for credit or refund relates to an overpayment attributable to a credit carryback, in lieu of the 3-year period of limitation prescribed in subsection (a), the period shall be that period which ends 3 years after the time prescribed by law for filing the return (including extensions thereof) for the taxable year of the unused credit which results in such carryback (or, with respect to any portion of a credit carryback from a taxable year attributable to a net operating loss carryback, capital loss carryback, or other credit carryback from a subsequent taxable year, the period shall be that period which ends 3 years after the time prescribed by law for filing the return, including extensions thereof, for such subsequent taxable year) or the period prescribed in subsection (c) in respect of such taxable year, whichever expires later. In the case of such a claim, the amount of the credit or refund may exceed the portion of the tax paid within the period provided in subsection (b)(2) or (c), whichever is applicable, to the extent of the amount of the overpayment attributable to such carryback.",
    "If the allowance of a credit or refund of an overpayment of tax attributable to a credit carryback is otherwise prevented by the operation of any law or rule of law other than section 7122, relating to compromises, such credit or refund may be allowed or made, if claim therefor is filed within the period provided in subparagraph (A) of this paragraph. In the case of any such claim for credit or refund, the determination by any court, including the Tax Court, in any proceeding in which the decision of the court has become final, shall not be conclusive with respect to any credit, and the effect of such credit, to the extent that such credit is affected by a credit carryback which was not in issue in such proceeding.",
    "For purposes of this paragraph, the term “credit carryback” means any business carryback under section 39.",
    "If the claim for credit or refund relates to an overpayment of the tax imposed by chapter 2 (relating to the tax on self-employment income) attributable to an agreement, or modification of an agreement, made pursuant to section 218 of the Social Security Act (relating to coverage of State and local employees), and if the allowance of a credit or refund of such overpayment is otherwise prevented by the operation of any law or rule of law other than section 7122 (relating to compromises), such credit or refund may be allowed or made if claim therefor is filed on or before the last day of the second year after the calendar year in which such agreement (or modification) is agreed to by the State and the Commissioner of Social Security.",
    "If the claim for credit or refund relates to an overpayment of tax imposed by subtitle A on account of the recapture, under section 4045 of the Employee Retirement Income Security Act of 1974, of amounts included in income for a prior taxable year, the 3-year period of limitation prescribed in subsection (a) shall be extended, for purposes of permitting a credit or refund of the amount of the recapture, until the date which occurs one year after the date on which such recaptured amount is paid by the taxpayer.",
    "If—",
    "the claim for credit or refund relates to an overpayment of the tax imposed by chapter 2 (relating to the tax on self-employment income) attributable to Tax Court determination in a proceeding under section 7436, and",
    "the allowance of a credit or refund of such overpayment is otherwise prevented by the operation of any law or rule of law other than section 7122 (relating to compromises),",
    "such credit or refund may be allowed or made if claim therefor is filed on or before the last day of the second year after the calendar year in which such determination becomes final.",
    "If the claim for credit or refund relates to an overpayment of tax imposed by subtitle A on account of—",
    "the reduction of uniformed services retired pay computed under section 1406 or 1407 of title 10, United States Code, or",
    "the waiver of such pay under section 5305 of title 38 of such Code,",
    "as a result of an award of compensation under title 38 of such Code pursuant to a determination by the Secretary of Veterans Affairs, the 3-year period of limitation prescribed in subsection (a) shall be extended, for purposes of permitting a credit or refund based upon the amount of such reduction or waiver, until the end of the 1-year period beginning on the date of such determination.",
    "Subparagraph (A) shall not apply with respect to any taxable year which began more than 5 years before the date of such determination.",
    "",
    "For purposes of any tax imposed by section 4912, chapter 42, or section 4975, the return referred to in subsection (a) shall be the return specified in section 6501( l )(1).",
    "",
    "In the case of an individual, the running of the periods specified in subsections (a), (b), and (c) shall be suspended during any period of such individual’s life that such individual is financially disabled.",
    "For purposes of paragraph (1), an individual is financially disabled if such individual is unable to manage his financial affairs by reason of a medically determinable physical or mental impairment of the individual which can be expected to result in death or which has lasted or can be expected to last for a continuous period of not less than 12 months. An individual shall not be considered to have such an impairment unless proof of the existence thereof is furnished in such form and manner as the Secretary may require.",
    "An individual shall not be treated as financially disabled during any period that such individual’s spouse or any other person is authorized to act on behalf of such individual in financial matters.",
    "For time return deemed filed and tax considered paid, see section 6513.",
    "For limitations with respect to certain credits against estate tax, see sections 2014(b) and 2015.",
    "For limitations in case of floor stocks refunds, see section 6412.",
    "For a period of limitations for credit or refund in the case of joint income returns after separate returns have been filed, see section 6013(b)(3).",
    "For limitations in case of payments under section 6420 (relating to gasoline used on farms), see section 6420(b).",
    "For limitations in case of payments under section 6421 (relating to gasoline used for certain nonhighway purposes or by local transit systems), see section 6421(d).",
    "For a period of limitations for refund of an overpayment of penalties imposed under section 6694 or 6695, see section 6696(d)(2)."]
  -- US:6512
  | .adjudicatedRefund =>
    ["If the Secretary has mailed to the taxpayer a notice of deficiency under section 6212(a) (relating to deficiencies of income, estate, gift, and certain excise taxes) and if the taxpayer files a petition with the Tax Court within the time prescribed in section 6213(a) (or 7481(c) with respect to a determination of statutory interest or section 7481(d) solely with respect to a determination of estate tax by the Tax Court), no credit or refund of income tax for the same taxable year, of gift tax for the same calendar year or calendar quarter, of estate tax in respect of the taxable estate of the same decedent, or of tax imposed by chapter 41, 42, 43, or 44 with respect to any act (or failure to act) to which such petition relates, in respect of which the Secretary has determined the deficiency shall be allowed or made and no suit by the taxpayer for the recovery of any part of the tax shall be instituted in any court except—",
    "As to overpayments determined by a decision of the Tax Court which has become final, and",
    "As to any amount collected in excess of an amount computed in accordance with the decision of the Tax Court which has become final, and",
    "As to any amount collected after the period of limitation upon the making of levy or beginning a proceeding in court for collection has expired; but in any such claim for credit or refund or in any such suit for refund the decision of the Tax Court which has become final, as to whether such period has expired before the notice of deficiency was mailed, shall be conclusive, and",
    "As to overpayments attributable to partnership items, in accordance with subchapter C of chapter 63, and",
    "As to any amount collected within the period during which the Secretary is prohibited from making the assessment or from collecting by levy or through a proceeding in court under the provisions of section 6213(a), and",
    "As to overpayments the Secretary is authorized to refund or credit pending appeal as provided in subsection (b).",
    "Except as provided by paragraph (3) and by section 7463, if the Tax Court finds that there is no deficiency and further finds that the taxpayer has made an overpayment of income tax for the same taxable year, of gift tax for the same calendar year or calendar quarter, of estate tax in respect of the taxable estate of the same decedent, or of tax imposed by chapter 41, 42, 43, or 44 with respect to any act (or failure to act) to which such petition relates, in respect of which the Secretary determined the deficiency, or finds that there is a deficiency but that the taxpayer has made an overpayment of such tax, the Tax Court shall have jurisdiction to determine the amount of such overpayment, and such amount shall, when the decision of the Tax Court has become final, be credited or refunded to the taxpayer. If a notice of appeal in respect of the decision of the Tax Court is filed under section 7483, the Secretary is authorized to refund or credit the overpayment determined by the Tax Court to the extent the overpayment is not contested on appeal.",
    "If, after 120 days after a decision of the Tax Court has become final, the Secretary has failed to refund the overpayment determined by the Tax Court, together with the interest thereon as provided in subchapter B of chapter 67, then the Tax Court, upon motion by the taxpayer, shall have jurisdiction to order the refund of such overpayment and interest. An order of the Tax Court disposing of a motion under this paragraph shall be reviewable in the same manner as a decision of the Tax Court, but only with respect to the matters determined in such order.",
    "No such credit or refund shall be allowed or made of any portion of the tax unless the Tax Court determines as part of its decision that such portion was paid—",
    "after the mailing of the notice of deficiency,",
    "within the period which would be applicable under section 6511(b)(2), (c), or (d), if on the date of the mailing of the notice of deficiency a claim had been filed (whether or not filed) stating the grounds upon which the Tax Court finds that there is an overpayment, or",
    "within the period which would be applicable under section 6511(b)(2), (c), or (d), in respect of any claim for refund filed within the applicable period specified in section 6511 and before the date of the mailing of the notice of deficiency—",
    "which had not been disallowed before that date,",
    "which had been disallowed before that date and in respect of which a timely suit for refund could have been commenced as of that date, or",
    "in respect of which a suit for refund had been commenced before that date and within the period specified in section 6532.",
    "In a case described in subparagraph (B) where the date of the mailing of the notice of deficiency is during the third year after the due date (with extensions) for filing the return of tax and no return was filed before such date, the applicable period under subsections (a) and (b)(2) of section 6511 shall be 3 years.",
    "The Tax Court shall have no jurisdiction under this subsection to restrain or review any credit or reduction made by the Secretary under section 6402.",
    "For provisions allowing determination of tax in title 11 cases, see section 505(a) of title 11 of the United States Code.",
    "For provision giving the Tax Court jurisdiction to award reasonable litigation costs in proceedings to enforce an overpayment determined by such court, see section 7430."]
  -- US:6513
  | .deemedReceipt =>
    ["For purposes of section 6511, any return filed before the last day prescribed for the filing thereof shall be considered as filed on such last day. For purposes of section 6511(b)(2) and (c) and section 6512, payment of any portion of the tax made before the last day prescribed for the payment of the tax shall be considered made on such last day. For purposes of this subsection, the last day prescribed for filing the return or paying the tax shall be determined without regard to any extension of time granted the taxpayer and without regard to any election to pay the tax in installments.",
    "For purposes of section 6511 or 6512—",
    "Any tax actually deducted and withheld at the source during any calendar year under chapter 24 shall, in respect of the recipient of the income, be deemed to have been paid by him on the 15th day of the fourth month following the close of his taxable year with respect to which such tax is allowable as a credit under section 31.",
    "Any amount paid as estimated income tax for any taxable year shall be deemed to have been paid on the last day prescribed for filing the return under section 6012 for such taxable year (determined without regard to any extension of time for filing such return).",
    "Any tax withheld at the source under chapter 3 or 4 shall, in respect of the recipient of the income, be deemed to have been paid by such recipient on the last day prescribed for filing the return under section 6012 for the taxable year (determined without regard to any extension of time for filing) with respect to which such tax is allowable as a credit under section 1462 or 1474(b). For this purpose, any exemption granted under section 6012 from the requirement of filing a return shall be disregarded.",
    "Notwithstanding subsection (a), for purposes of section 6511 with respect to any tax imposed by chapter 3, 4, 21, or 24—",
    "If a return for any period ending with or within a calendar year is filed before April 15 of the succeeding calendar year, such return shall be considered filed on April 15 of such succeeding calendar year; and",
    "If a tax with respect to remuneration or other amount paid during any period ending with or within a calendar year is paid before April 15 of the succeeding calendar year, such tax shall be considered paid on April 15 of such succeeding calendar year.",
    "If any overpayment of income tax is, in accordance with section 6402(b), claimed as a credit against estimated tax for the succeeding taxable year, such amount shall be considered as a payment of the income tax for the succeeding taxable year (whether or not claimed as a credit in the return of estimated tax for such succeeding taxable year), and no claim for credit or refund of such overpayment shall be allowed for the taxable year in which the overpayment arises.",
    "Notwithstanding subsection (a), for purposes of section 6511 any payment of tax imposed by chapter 23 which, pursuant to section 6157, is made for a calendar quarter or other period within a calendar year shall, if made before the last day prescribed for filing the return for the calendar year (determined without regard to any extension of time for filing), be considered made on such last day."]
  -- US:6515
  | .refundReferences =>
    ["For limitations in case of—",
    "Deficiency dividends of a personal holding company, see section 547.",
    "Tentative carry-back adjustments, see section 6411.",
    "Service in a combat zone, etc., see section 7508.",
    "Suits for refund by taxpayers, see section 6532(a).",
    "Deficiency dividends of a regulated investment company or real estate investment trust, see section 860."]
end TaxLaw.BusinessCreditsWineCharacteristicsLaw
