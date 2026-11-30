import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.BusinessCreditsTransactionSurtaxLaw
open Lean

inductive Code where
  | tanningCharge
  | procurementCharge
  | drugNegotiation
  | saleRelief
  | saleRegistration
  | saleResumption
  | priceUnderMaker
  | leasedArticle
  | selfMadeUse
  | coalDuty
  | doseDuty
  | doseDefined
  | sportDuty
  | anglingGoods
  | armsExclusion
  | retailFuel
  | waterwayFuel
  | fractionalFuel
  | mandatoryFuelNumber
  | officerFuelDuty
  | benefitFuelReport
  | exchangedFuel
  | terminalImposition
  | dieselRelief
  | fuelClasses
  | userRecovery
  | oilCharge
  | oilCredit
  | industrialLevy
  | industrialUses
  | substanceLevy
  | listedSubstance
  | ozoneSale
  | ozoneRecovery
  | spiritTax
  | spiritScope
  | ingredientRate
  | wineLevy
  | beerLevy
  | beerScope
  | rateDenial
  | removalPurpose
  | spiritLien
  | distillerPerson
  | removalAssessment
  | spiritShortage
  | withdrawalClass
  | bondedReturn
  | subsequentGauge
  | bulkSpiritImport
  | alcoholMethod
  | periodicAlcoholTax
  | taxExportReturns
  | beverageDisaster
  | diplomaticEntry
  | flavorDeduction
  | leafDisaster
  | productAllowance
  | taxpayerForWine
  | returnedWine
  | breweryExemption
  | beerCollection
  | beerRecoveries
  | cellarRemoval
  | lostInCellar
  | cellarWineSpirit
  | beerTransfer
  | equipmentNotice
  | spiritEstablishment
  | producerBond
  | exportSecurity
  | replaceSurety
  | securityReferences
  | coveredSite
  | setupRegistration
  | producerSign
  | fuelOperatingPermit
  | authorizedCellar
  | brewerBond
  | breweryPremises
  | breweryCitations
  | treasuryBonds
  | wholesaleBooks
  | retailBooks
  | preserveRecords
  | industrialPackage
  | sourceRestriction
  | containerMark
  | saleContainer
  | regulatedOperation
  | officerAccess
  | officialMeasurement
  | spiritRecords
  | productionEntry
  | operatingNotice
  | materialAuthority
  | industrialReferences
  | cellarIdentification
  | breweryRecords
  | assignedRevenue
  | chapterRecords
  | revenueProsecution
  | userLicensing
  | useSecurity
  | authorizedArticles
  | dispositionReports
  | institutionExperiment
  | territoryAlcohol
  | vinegarRegistration
  | vinegarOperation
  | vinegarTax
  | fruitException
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .tanningCharge => "US:5000B"
  | .procurementCharge => "US:5000C"
  | .drugNegotiation => "US:5000D"
  | .saleRelief => "US:4221"
  | .saleRegistration => "US:4222"
  | .saleResumption => "US:4223"
  | .priceUnderMaker => "US:4216"
  | .leasedArticle => "US:4217"
  | .selfMadeUse => "US:4218"
  | .coalDuty => "US:4121"
  | .doseDuty => "US:4131"
  | .doseDefined => "US:4132"
  | .sportDuty => "US:4161"
  | .anglingGoods => "US:4162"
  | .armsExclusion => "US:4182"
  | .retailFuel => "US:4041"
  | .waterwayFuel => "US:4042"
  | .fractionalFuel => "US:4043"
  | .mandatoryFuelNumber => "US:4101"
  | .officerFuelDuty => "US:4103"
  | .benefitFuelReport => "US:4104"
  | .exchangedFuel => "US:4105"
  | .terminalImposition => "US:4081"
  | .dieselRelief => "US:4082"
  | .fuelClasses => "US:4083"
  | .userRecovery => "US:4084"
  | .oilCharge => "US:4611"
  | .oilCredit => "US:4612"
  | .industrialLevy => "US:4661"
  | .industrialUses => "US:4662"
  | .substanceLevy => "US:4671"
  | .listedSubstance => "US:4672"
  | .ozoneSale => "US:4681"
  | .ozoneRecovery => "US:4682"
  | .spiritTax => "US:5001"
  | .spiritScope => "US:5002"
  | .ingredientRate => "US:5010"
  | .wineLevy => "US:5041"
  | .beerLevy => "US:5051"
  | .beerScope => "US:5052"
  | .rateDenial => "US:5067"
  | .removalPurpose => "US:5003"
  | .spiritLien => "US:5004"
  | .distillerPerson => "US:5005"
  | .removalAssessment => "US:5006"
  | .spiritShortage => "US:5008"
  | .withdrawalClass => "US:5214"
  | .bondedReturn => "US:5215"
  | .subsequentGauge => "US:5223"
  | .bulkSpiritImport => "US:5232"
  | .alcoholMethod => "US:5007"
  | .periodicAlcoholTax => "US:5061"
  | .taxExportReturns => "US:5062"
  | .beverageDisaster => "US:5064"
  | .diplomaticEntry => "US:5066"
  | .flavorDeduction => "US:5114"
  | .leafDisaster => "US:5708"
  | .productAllowance => "US:5042"
  | .taxpayerForWine => "US:5043"
  | .returnedWine => "US:5044"
  | .breweryExemption => "US:5053"
  | .beerCollection => "US:5054"
  | .beerRecoveries => "US:5056"
  | .cellarRemoval => "US:5362"
  | .lostInCellar => "US:5370"
  | .cellarWineSpirit => "US:5373"
  | .beerTransfer => "US:5414"
  | .equipmentNotice => "US:5101"
  | .spiritEstablishment => "US:5171"
  | .producerBond => "US:5173"
  | .exportSecurity => "US:5175"
  | .replaceSurety => "US:5176"
  | .securityReferences => "US:5177"
  | .coveredSite => "US:5178"
  | .setupRegistration => "US:5179"
  | .producerSign => "US:5180"
  | .fuelOperatingPermit => "US:5181"
  | .authorizedCellar => "US:5351"
  | .brewerBond => "US:5401"
  | .breweryPremises => "US:5402"
  | .breweryCitations => "US:5403"
  | .treasuryBonds => "US:5551"
  | .wholesaleBooks => "US:5121"
  | .retailBooks => "US:5122"
  | .preserveRecords => "US:5123"
  | .industrialPackage => "US:5131"
  | .sourceRestriction => "US:5132"
  | .containerMark => "US:5206"
  | .saleContainer => "US:5301"
  | .regulatedOperation => "US:5201"
  | .officerAccess => "US:5203"
  | .officialMeasurement => "US:5204"
  | .spiritRecords => "US:5207"
  | .productionEntry => "US:5211"
  | .operatingNotice => "US:5221"
  | .materialAuthority => "US:5222"
  | .industrialReferences => "US:5244"
  | .cellarIdentification => "US:5368"
  | .breweryRecords => "US:5415"
  | .assignedRevenue => "US:5553"
  | .chapterRecords => "US:5555"
  | .revenueProsecution => "US:5557"
  | .userLicensing => "US:5271"
  | .useSecurity => "US:5272"
  | .authorizedArticles => "US:5273"
  | .dispositionReports => "US:5291"
  | .institutionExperiment => "US:5312"
  | .territoryAlcohol => "US:5314"
  | .vinegarRegistration => "US:5502"
  | .vinegarOperation => "US:5504"
  | .vinegarTax => "US:5505"
  | .fruitException => "US:5511"

def Code.words : Code → List String
  -- US:5000B
  | .tanningCharge =>
    ["There is hereby imposed on any indoor tanning service a tax equal to 10 percent of the amount paid for such service (determined without regard to this section), whether paid by insurance or otherwise.",
    "For purposes of this section—",
    "The term “indoor tanning service” means a service employing any electronic product designed to incorporate 1 or more ultraviolet lamps and intended for the irradiation of an individual by ultraviolet radiation, with wavelengths in air between 200 and 400 nanometers, to induce skin tanning.",
    "Such term does not include any phototherapy service performed by a licensed medical professional.",
    "The tax imposed by this section shall be paid by the individual on whom the service is performed.",
    "Every person receiving a payment for services on which a tax is imposed under subsection (a) shall collect the amount of the tax from the individual on whom the service is performed and remit such tax quarterly to the Secretary at such time and in such manner as provided by the Secretary.",
    "Where any tax imposed by subsection (a) is not paid at the time payments for indoor tanning services are made, then to the extent that such tax is not collected, such tax shall be paid by the person who performs the service."]
  -- US:5000C
  | .procurementCharge =>
    ["There is hereby imposed on any foreign person that receives a specified Federal procurement payment a tax equal to 2 percent of the amount of such specified Federal procurement payment.",
    "For purposes of this section, the term “specified Federal procurement payment” means any payment made pursuant to a contract with the Government of the United States for—",
    "the provision of goods, if such goods are manufactured or produced in any country which is not a party to an international procurement agreement with the United States, or",
    "the provision of services, if such services are provided in any country which is not a party to an international procurement agreement with the United States.",
    "For purposes of this section, the term “foreign person” means any person other than a United States person.",
    "The amount deducted and withheld under chapter 3 shall be increased by the amount of tax imposed by this section on such payment.",
    "For purposes of subtitle F, any tax imposed by this section shall be treated as a tax imposed by subtitle A."]
  -- US:5000D
  | .drugNegotiation =>
    ["There is hereby imposed on the sale by the manufacturer, producer, or importer of any designated drug during a day described in subsection (b) a tax in an amount such that the applicable percentage is equal to the ratio of—",
    "such tax, divided by",
    "the sum of such tax and the price for which so sold.",
    "A day is described in this subsection with respect to a designated drug if it is a day during one of the following periods:",
    "The period beginning on the March 1st (or, in the case of initial price applicability year 2026, the October 2nd) immediately following the date on which such drug is included on the list published under section 1192(a) of the Social Security Act and ending on the earlier of—",
    "the first date on which the manufacturer of such designated drug has in place an agreement described in section 1193(a) of such Act with respect to such drug, or",
    "the date that the Secretary of Health and Human Services has made a determination described in section 1192(c)(1) of such Act with respect to such designated drug.",
    "The period beginning on the November 2nd immediately following the March 1st described in paragraph (1) (or, in the case of initial price applicability year 2026, the August 2nd immediately following the October 2nd described in such paragraph) and ending on the earlier of—",
    "the first date on which the manufacturer of such designated drug and the Secretary of Health and Human Services have agreed to a maximum fair price under an agreement described in section 1193(a) of the Social Security Act, or",
    "the date that the Secretary of Health and Human Services has made a determination described in section 1192(c)(1) of such Act with respect to such designated drug.",
    "In the case of any designated drug which is a selected drug (as defined in section 1192(c) of the Social Security Act) that the Secretary of Health and Human Services has selected for renegotiation under section 1194(f) of such Act, the period beginning on the November 2nd of the year that begins 2 years prior to the first initial price applicability year of the price applicability period for which the maximum fair price established pursuant to such renegotiation applies and ending on the earlier of—",
    "the first date on which the manufacturer of such designated drug has agreed to a renegotiated maximum fair price under such agreement, or",
    "the date that the Secretary of Health and Human Services has made a determination described in section 1192(c)(1) of such Act with respect to such designated drug.",
    "With respect to information that is required to be submitted to the Secretary of Health and Human Services under an agreement described in section 1193(a) of the Social Security Act, the period beginning on the date on which such Secretary certifies that such information is overdue and ending on the date that such information is so submitted.",
    "A day shall not be taken into account as a day during a period described in subsection (b) if such day is also a day during the period—",
    "beginning on the first date on which—",
    "the notice of terminations of all applicable agreements of the manufacturer have been received by the Secretary of Health and Human Services, and",
    "none of the drugs of the manufacturer of the designated drug are covered by an agreement under section 1860D–14A or 1860D–14C of the Social Security Act, and",
    "ending on the last day of February following the earlier of—",
    "the first day after the date described in subparagraph (A) on which the manufacturer enters into any subsequent applicable agreement, or",
    "the first date any drug of the manufacturer of the designated drug is covered by an agreement under section 1860D–14A or 1860D–14C of the Social Security Act.",
    "For purposes of this subsection, the term “applicable agreement” means the following:",
    "An agreement under—",
    "the Medicare coverage gap discount program under section 1860D–14A of the Social Security Act, or",
    "the manufacturer discount program under section 1860D–14C of such Act.",
    "A rebate agreement described in section 1927(b) of such Act.",
    "For purposes of this section, the term “applicable percentage” means—",
    "in the case of sales of a designated drug during the first 90 days described in subsection (b) with respect to such drug, 65 percent,",
    "in the case of sales of such drug during the 91st day through the 180th day described in subsection (b) with respect to such drug, 75 percent,",
    "in the case of sales of such drug during the 181st day through the 270th day described in subsection (b) with respect to such drug, 85 percent, and",
    "in the case of sales of such drug during any subsequent day, 95 percent.",
    "For purposes of this section—",
    "The term “designated drug” means any negotiation-eligible drug (as defined in section 1192(d) of the Social Security Act) included on the list published under section 1192(a) of such Act which is manufactured or produced in the United States or entered into the United States for consumption, use, or warehousing.",
    "The term “United States” has the meaning given such term by section 4612(a)(4).",
    "The terms “initial price applicability year”, “price applicability period”, and “maximum fair price” have the meaning given such terms in section 1191 of the Social Security Act.",
    "Rules similar to the rules of paragraphs (2) and (4) of section 4132(c) shall apply for purposes of this section.",
    "In the case of a sale which was timed for the purpose of avoiding the tax imposed by this section, the Secretary may treat such sale as occurring during a day described in subsection (b).",
    "Rules similar to the rules of section 4662(e) (other than section 4662(e)(2)(A)(ii)(II)) shall apply for purposes of this chapter.",
    "The Secretary shall prescribe such regulations and other guidance as may be necessary to carry out this section."]
  -- US:4221
  | .saleRelief =>
    ["Under regulations prescribed by the Secretary, no tax shall be imposed under this chapter (other than under section 4121 or 4081) on the sale by the manufacturer (or under subchapter C of chapter 31 on the first retail sale) of an article—",
    "for use by the purchaser for further manufacture, or for resale by the purchaser to a second purchaser for use by such second purchaser in further manufacture,",
    "for export, or for resale by the purchaser to a second purchaser for export,",
    "for use by the purchaser as supplies for vessels or aircraft,",
    "to a State or local government for the exclusive use of a State or local government,",
    "to a nonprofit educational organization for its exclusive use, or",
    "to a qualified blood collector organization (as defined in section 7701(a)(49)) for such organization’s exclusive use in the collection, storage, or transportation of blood,",
    "but only if such exportation or use is to occur before any other use. Paragraphs (4), (5), and (6) shall not apply to the tax imposed by section 4064. In the case of taxes imposed by section 4051 or 4071, paragraphs (4) and (5) shall not apply on and after October 1, 2028 . In the case of the tax imposed by section 4131, paragraphs (3), (4), and (5) shall not apply and paragraph (2) shall apply only if the use of the exported vaccine meets such requirements as the Secretary may by regulations prescribe. In the case of taxes imposed by subchapter C or D, paragraph (6) shall not apply.",
    "Where an article has been sold free of tax under subsection (a)—",
    "for resale by the purchaser to a second purchaser for use by such second purchaser in further manufacture, or",
    "for export, or for resale by the purchaser to a second purchaser for export,",
    "subsection (a) shall cease to apply in respect of such sale of such article unless, within the 6-month period which begins on the date of the sale by the manufacturer (or, if earlier, on the date of shipment by the manufacturer), the manufacturer receives proof that the article has been exported or resold for use in further manufacture.",
    "In the case of any article sold free of tax under this section (other than a sale to which subsection (b) applies), and in the case of any article sold free of tax under section 4053(6), if the manufacturer in good faith accepts a certification by the purchaser that the article will be used in accordance with the applicable provisions of law, no tax shall thereafter be imposed under this chapter in respect of such sale by such manufacturer.",
    "For purposes of this section—",
    "The term “manufacturer” includes a producer or importer of an article, and, in the case of taxes imposed by subchapter C of chapter 31, includes the retailer with respect to the first retail sale.",
    "The term “export” includes shipment to a possession of the United States; and the term “exported” includes shipped to a possession of the United States.",
    "The term “supplies for vessels or aircraft” means fuel supplies, ships’ stores, sea stores, or legitimate equipment on vessels of war of the United States or of any foreign nation, vessels employed in the fisheries or in the whaling business, or vessels actually engaged in foreign trade or trade between the Atlantic and Pacific ports of the United States or between the United States and any of its possessions. For purposes of the preceding sentence, the term “vessels” includes civil aircraft employed in foreign trade or trade between the United States and any of its possessions, and the term “vessels of war of the United States or of any foreign nation” includes aircraft owned by the United States or by any foreign nation and constituting a part of the armed forces thereof.",
    "The term “State or local government” means any State, any political subdivision thereof, or the District of Columbia.",
    "The term “nonprofit educational organization” means an educational organization described in section 170(b)(1)(A)(ii) which is exempt from income tax under section 501(a). The term also includes a school operated as an activity of an organization described in section 501(c)(3) which is exempt from income tax under section 501(a), if such school normally maintains a regular faculty and curriculum and normally has a regularly enrolled body of pupils or students in attendance at the place where its educational activities are regularly carried on.",
    "An article shall be treated as sold for use in further manufacture if—",
    "such article is sold for use by the purchaser as material in the manufacture or production of, or as a component part of, another article taxable under this chapter to be manufactured or produced by him; or",
    "in the case of gasoline taxable under section 4081, such gasoline is sold for use by the purchaser, for nonfuel purposes, as a material in the manufacture or production of another article to be manufactured or produced by him.",
    "The term “qualified bus” means—",
    "an intercity or local bus, and",
    "a school bus.",
    "The term “intercity or local bus” means any automobile bus which is used predominantly in furnishing (for compensation) passenger land transportation available to the general public if—",
    "such transportation is scheduled and along regular routes, or",
    "the seating capacity of such bus is at least 20 adults (not including the driver).",
    "The term “school bus” means any automobile bus substantially all the use of which is in transporting students and employees of schools. For purposes of the preceding sentence, the term “school” means an educational organization which normally maintains a regular faculty and curriculum and normally has a regularly enrolled body of pupils or students in attendance at the place where its educational activities are carried on.",
    "In the case of articles sold for use as supplies for aircraft, the privileges granted under subsection (a)(3) in respect of civil aircraft employed in foreign trade or trade between the United States and any of its possessions, in respect of aircraft registered in a foreign country, shall be allowed only if the Secretary of the Treasury has been advised by the Secretary of Commerce that he has found that such foreign country allows, or will allow, substantially reciprocal privileges in respect of aircraft registered in the United States. If the Secretary of the Treasury is advised by the Secretary of Commerce that he has found that a foreign country has discontinued or will discontinue the allowance of such privileges, the privileges granted under subsection (a)(3) shall not apply thereafter in respect of civil aircraft registered in that foreign country and employed in foreign trade or trade between the United States and any of its possessions.",
    "Under regulations prescribed by the Secretary, no tax shall be imposed under section 4071 on the sale by the manufacturer of a tire if—",
    "such tire is sold for use by the purchaser for sale on or in connection with the sale of another article manufactured or produced by such purchaser; and",
    "such other article is to be sold by such purchaser in a sale which either will satisfy the requirements of paragraph (2), (3), (4), or (5) of subsection (a) for a tax-free sale, or would satisfy such requirements but for the fact that such other article is not subject to tax under this chapter.",
    "Where a tire has been sold free of tax under this paragraph, this paragraph shall cease to apply unless, within the 6-month period which begins on the date of the sale by him (or, if earlier, on the date of the shipment by him), the manufacturer of such tire receives proof that the other article referred to in clause (ii) of subparagraph (A) has been sold in a manner which satisfies the requirements of such clause (ii) (including in the case of a sale for export, proof of export of such other article).",
    "Paragraph (1) of subsection (a) shall not apply with respect to the tax imposed under section 4071 on the sale of a tire.",
    "Under regulations prescribed by the Secretary, the tax imposed by section 4071 shall not apply in the case of tires sold for use by the purchaser on or in connection with a qualified bus."]
  -- US:4222
  | .saleRegistration =>
    ["Except as provided in subsection (b), section 4221 shall not apply with respect to the sale of any article unless the manufacturer, the first purchaser, and the second purchaser (if any) are all registered under this section. Registration under this section shall be made at such time, in such manner and form, and subject to such terms and conditions, as the Secretary may by regulations prescribe. A registration under this section may be used only in accordance with regulations prescribed under this section.",
    "Subsection (a) shall not apply to any State or local government in connection with the purchase by it of any article if such State or local government complies with such regulations relating to the use of exemption certificates in lieu of registration as the Secretary shall prescribe to carry out the purpose of this paragraph.",
    "Subject to such regulations as the Secretary may prescribe for the purpose of this paragraph, the Secretary may relieve the purchaser or the second purchaser, or both, from the requirement of registering under this section.",
    "Subsection (a) shall apply to purchases and sales by the United States only to the extent provided by regulations prescribed by the Secretary.",
    "",
    "Subsection (a) shall not apply to a sale of an article for use by the purchaser as supplies for any vessel or aircraft if such purchaser complies with such regulations relating to the use of exemption certificates in lieu of registration as the Secretary shall prescribe to carry out the purpose of this paragraph.",
    "Under regulations prescribed by the Secretary, the registration of any person under this section may be denied, revoked, or suspended if the Secretary determines—",
    "that such person has used such registration to avoid the payment of any tax imposed by this chapter, or to postpone or in any manner to interfere with the collection of any such tax, or",
    "that such denial, revocation, or suspension is necessary to protect the revenue.",
    "The denial, revocation, or suspension under this subsection shall be in addition to any penalty provided by law for any act or failure to act.",
    "The provisions of this section may be extended to, and made applicable with respect to, the exemptions provided by sections 4053(6), 4064(b)(1)(C), 4101, and 4182(b), and the exemptions authorized under section 4293 in respect of the taxes imposed by this chapter, to the extent provided by regulations prescribed by the Secretary.",
    "Terms used in this section which are defined in section 4221(d) shall have the meaning given to them by section 4221(d)."]
  -- US:4223
  | .saleResumption =>
    ["For purposes of this chapter, a manufacturer or producer to whom an article is sold or resold free of tax under section 4221(a)(1) for use by him in further manufacture shall be treated as the manufacturer or producer of such article.",
    "If the manufacturer or producer referred to in subsection (a) incurs liability for tax under this chapter on his sale or use of an article referred to in subsection (a) and the tax is based on the price for which the article is sold, the article shall be treated as having been sold by him—",
    "at the price for which the article was sold by him (or, where the tax is on his use of the article, at the price referred to in section 4218(c)); or",
    "if he so elects and establishes such price to the satisfaction of the Secretary—",
    "at the price for which the article was sold to him; or",
    "at the price for which the article was sold by the person who (without regard to subsection (a)) is the manufacturer, producer, or importer of such article.",
    "For purposes of this subsection, the price for which the article was sold shall be determined as provided in section 4216. For purposes of paragraph (2) no adjustment or readjustment shall be made in such price by reason of any discount, rebate, allowance, return or repossession of a container or covering, or otherwise. An election under paragraph (2) shall be made in the return reporting the tax applicable to the sale or use of the article, and may not be revoked."]
  -- US:4216
  | .priceUnderMaker =>
    ["In determining, for the purposes of this chapter, the price for which an article is sold, there shall be included any charge for coverings and containers of whatever nature, and any charge incident to placing the article in condition packed ready for shipment, but there shall be excluded the amount of tax imposed by this chapter, whether or not stated as a separate charge. A transportation, delivery, insurance, installation, or other charge (not required by the foregoing sentence to be included) shall be excluded from the price only if the amount thereof is established to the satisfaction of the Secretary in accordance with the regulations.",
    "If an article is—",
    "sold at retail,",
    "sold on consignment, or",
    "sold (otherwise than through an arm’s length transaction) at less than the fair market price,",
    "the tax under this chapter shall (if based on the price for which the article is sold) be computed on the price for which such articles are sold, in the ordinary course of trade, by manufacturers or producers thereof, as determined by the Secretary. In the case of an article sold at retail, the computation under the preceding sentence shall be on whichever of the following prices is the lower: (i) the price for which such article is sold, or (ii) the highest price for which such articles are sold to wholesale distributors, in the ordinary course of trade, by manufacturers or producers thereof, as determined by the Secretary. This paragraph shall not apply if paragraph (2) applies.",
    "If an article is sold at retail or to a retailer, and if—",
    "the manufacturer, producer, or importer of such article regularly sells such articles at retail or to retailers, as the case may be,",
    "the manufacturer, producer, or importer of such article regularly sells such articles to one or more wholesale distributors in arm’s length transactions and he establishes that his prices in such cases are determined without regard to any tax benefit under this paragraph, and",
    "the transaction is an arm’s length transaction,",
    "the tax under this chapter shall (if based on the price for which the article is sold) be computed on whichever of the following prices is the lower: (i) the price for which such article is sold, or (ii) the highest price for which such articles are sold by such manufacturer, producer, or importer to wholesale distributors (other than special dealers).",
    "Except as provided in paragraph (4), for purposes of paragraph (1), if—",
    "the manufacturer, producer, or importer of an article regularly sells such article to a distributor which is a member of the same affiliated group of corporations (as defined in section 1504(a)) as the manufacturer, producer, or importer, and",
    "such distributor regularly sells such article to one or more independent retailers, but does not regularly sell to wholesale distributors,",
    "the constructive sale price of such article shall be 90 percent of the lowest price for which such distributor regularly sells such article in arm’s-length transactions to such independent retailers. The price determined under this paragraph shall not be adjusted for any exclusion (except for the tax imposed on such article) or readjustments under subsections (a) and (e) and under section 6416(b)(1). If both this paragraph and paragraph (4) apply with respect to an article, the constructive sale price for such article shall be the lower of the constructive sale price determined under this paragraph or paragraph (4).",
    "For purposes of paragraph (1), if—",
    "the manufacturer, producer, or importer of an article regularly sells (except for tax-free sales) only to a distributor which is a member of the same affiliated group of corporations (as defined in section 1504(a)) as the manufacturer, producer, or importer,",
    "the distributor regularly sells (except for tax-free sales) such article only to retailers, and",
    "the normal method of sales for such articles within the industry by manufacturers, producers, or importers is to sell such articles in arm’s-length transactions to distributors,",
    "the constructive sale price for such article shall be the price at which such article is sold to retailers by the distributor, reduced by a percentage of such price equal to the percentage which (i) the difference between the price for which comparable articles are sold to wholesale distributors, in the ordinary course of trade, by manufacturers or producers thereof, and the price at which such wholesale distributors in arm’s-length transactions sell such comparable articles to retailers, is of (ii) the price at which such wholesale distributors in arm’s-length transactions sell such comparable articles to retailers. The price determined under this paragraph shall not be adjusted for any exclusion (except for the tax imposed on such article) or readjustment under subsections (a) and (e) and under section 6416(b)(1).",
    "For purposes of paragraphs (1) and (3), the lowest price shall be determined—",
    "without requiring that any given percentage of sales be made at that price, and",
    "without including any fixed amount to which the purchaser has a right as a result of contractual arrangements existing at the time of the sale.",
    "In the case of—",
    "a lease (other than a lease to which section 4217(b) applies),",
    "a contract for the sale of an article wherein it is provided that the price shall be paid by installments and title to the article sold does not pass until a future date notwithstanding partial payment by installments,",
    "a conditional sale, or",
    "a chattel mortgage arrangement wherein it is provided that the sales price shall be paid in installments,",
    "there shall be paid upon each payment with respect to the article a percentage of such payment equal to the rate of tax in effect on the date such payment is due.",
    "If installment accounts, with respect to payments on which tax is being computed as provided in subsection (c), are sold or otherwise disposed of, then subsection (c) shall not apply with respect to any subsequent payments on such accounts (other than subsequent payments on returned accounts with respect to which credit or refund is allowable by reason of section 6416(b)(5)), but instead—",
    "there shall be paid an amount equal to the difference between (A) the tax previously paid on the payments on such installment accounts, and (B) the total tax which would be payable if such installment accounts had not been sold or otherwise disposed of (computed as provided in subsection (c)); except that",
    "if any such sale is pursuant to the order of, or subject to the approval of, a court of competent jurisdiction in a bankruptcy or insolvency proceeding, the amount computed under paragraph (1) shall not exceed the sum of the amounts computed by multiplying (A) the proportionate share of the amount for which such accounts are sold which is allocable to each unpaid installment payment by (B) the rate of tax under this chapter in effect on the date such unpaid installment payment is or was due.",
    "The sum of the amounts payable under this subsection and subsection (c) in respect of the sale of any article shall not exceed the total tax.",
    "In determining, for purposes of this chapter, the price for which an article is sold, there shall be excluded a charge for local advertising (as defined in paragraph (4)) to the extent that such charge—",
    "does not exceed 5 percent of the price for which the article is sold (as determined under this section by excluding any charge for local advertising),",
    "is a separate charge made when the article is sold, and",
    "is intended to be refunded to the purchaser or any subsequent vendee in reimbursement of costs incurred for local advertising.",
    "In the case of any such charge (or portion thereof) which is not so refunded before the first day of the fifth calendar month following the calendar year during which the article was sold, the exclusion provided by the preceding sentence shall cease to apply as of such first day.",
    "In the case of articles upon the sale of which tax was imposed under the same section of this chapter—",
    "The sum of (i) the aggregate of the charges for local advertising excluded under paragraph (1), plus (ii) the aggregate of the readjustments for local advertising under section 6416(b)(1) (relating to credits or refunds for price readjustments), shall not exceed",
    "5 percent of the aggregate of the prices (determined under this section by excluding all charges for local advertising) at which such articles were sold in sales on which tax was imposed by such section of this chapter.",
    "The preceding sentence shall be applied to each manufacturer, producer, and importer as of the close of each calendar quarter, taking into account the items specified in subparagraphs (A) and (B) for such calendar quarter and preceding calendar quarters in the same calendar year.",
    "Except to the extent provided by paragraphs (1) and (2), no charge or expenditure for advertising shall serve, for purposes of this section or section 6416(b)(1), as the basis for an exclusion from, or as a readjustment of, the price of any article.",
    "For purposes of this section and section 6416(b)(1), the term “local advertising” means only advertising which—",
    "is initiated or obtained by the purchaser or any subsequent vendee,",
    "names the article for which the price is determinable under this section and states the location at which such article may be purchased at retail, and",
    "is broadcast over a radio station or television station, appears in a newspaper or magazine, or is displayed by means of an outdoor advertising sign or poster."]
  -- US:4217
  | .leasedArticle =>
    ["For purposes of this chapter, the lease of an article (including any renewal or any extension of a lease or any subsequent lease of such article) by the manufacturer, producer, or importer shall be considered a sale of such article.",
    "In the case of any lease described in subsection (a) of an article taxable under this chapter, if the tax under this chapter is based on the price for which such articles are sold, there shall be paid on each lease payment with respect to such article a percentage of such payment equal to the rate of tax in effect on the date of such payment, until the total of the tax payments under such lease and any prior lease to which this subsection applies equals the total tax.",
    "For purposes of this section, the term “total tax” means—",
    "except as provided in paragraph (2), the tax computed on the constructive sale price for such article which would be determined under section 4216(b) if such article were sold at retail on the date of the first lease to which subsection (b) applies; or",
    "if the first lease to which subsection (b) applies is not the first lease of the article, the tax computed on the fair market value of such article on the date of the first lease to which subsection (b) applies.",
    "Any such computation of tax shall be made at the applicable rate specified in this chapter in effect on the date of the first lease to which subsection (b) applies.",
    "Subsection (b) shall not apply to any lease of an article unless at the time of making the lease, or any prior lease of such article to which subsection (b) applies, the person making the lease or prior lease was also engaged in the business of selling in arm’s length transactions the same type and model of article.",
    "If the taxpayer sells an article before the total tax has become payable, then the tax payable on such sale shall be whichever of the following is the smaller:",
    "the difference between (i) the tax imposed on lease payments under leases of such article to which subsection (b) applies, and (ii) the total tax, or",
    "a tax computed, at the rate in effect on the date of the sale, on the price for which the article is sold.",
    "For purposes of subparagraph (B), if the sale is at arm’s length, section 4216(b) shall not apply.",
    "If the taxpayer sells an article after the total tax has become payable, no tax shall be imposed under this chapter on such sale.",
    "In the case of the lease of an automobile the sale of which by the manufacturer would be taxable under section 4064, the foregoing provisions of this section shall not apply, but, for purposes of this chapter—",
    "the first lease of such automobile by the manufacturer shall be considered to be a sale, and",
    "any lease of such automobile by the manufacturer after the first lease of such automobile shall not be considered to be a sale.",
    "In the case of a lease described in paragraph (1)(A)—",
    "there shall be paid by the manufacturer on each lease payment that portion of the total gas guzzler tax which bears the same ratio to such total gas guzzler tax as such payment bears to the total amount to be paid under such lease,",
    "if such lease is canceled, or the automobile is sold or otherwise disposed of, before the total gas guzzler tax is payable, there shall be paid by the manufacturer on such cancellation, sale, or disposition the difference between the tax imposed under subparagraph (A) on the lease payments and the total gas guzzler tax, and",
    "if the automobile is sold or otherwise disposed of after the total gas guzzler tax is payable, no tax shall be imposed under section 4064 on such sale or disposition.",
    "For purposes of this subsection—",
    "The term “manufacturer” includes a producer or importer.",
    "The term “total gas guzzler tax” means the tax imposed by section 4064, computed at the rate in effect on the date of the first lease."]
  -- US:4218
  | .selfMadeUse =>
    ["If any person manufactures, produces, or imports an article (other than a tire taxable under section 4071) and uses it (otherwise than as material in the manufacture or production of, or as a component part of, another article taxable under this chapter to be manufactured or produced by him), then he shall be liable for tax under this chapter in the same manner as if such article were sold by him. This subsection shall not apply in the case of gasoline used by any person, for nonfuel purposes, as a material in the manufacture or production of another article to be manufactured or produced by him. For the purpose of applying the first sentence of this subsection to coal taxable under section 4121, the words “(otherwise than as material in the manufacture or production of, or as a component part of, another article taxable under this chapter to be manufactured or produced by him)” shall be disregarded.",
    "If any person manufactures, produces, or imports a tire taxable under section 4071, and sells it on or in connection with the sale of any article, or uses it, then he shall be liable for tax under this chapter in the same manner as if such article were sold by him.",
    "Except as provided in section 4223(b), in any case in which a person is made liable for tax by the preceding provisions of this section, the tax (if based on the price for which the article is sold) shall be computed on the price at which such or similar articles are sold, in the ordinary course of trade, by manufacturers, producers, or importers, thereof, as determined by the Secretary."]
  -- US:4121
  | .coalDuty =>
    ["There is hereby imposed on coal from mines located in the United States sold by the producer, a tax equal to the rate per ton determined under subsection (b).",
    "The amount of the tax imposed by paragraph (1) with respect to a ton of coal shall not exceed the applicable percentage (determined under subsection (b)) of the price at which such ton of coal is sold by the producer.",
    "For purposes of subsection (a)—",
    "the rate of tax on coal from underground mines shall be $1.10,",
    "the rate of tax on coal from surface mines shall be $.55, and",
    "the applicable percentage shall be 4.4 percent.",
    "The tax imposed by subsection (a) shall not apply in the case of lignite.",
    "For purposes of this subchapter—",
    "Coal shall be treated as produced from a surface mine if all of the geological matter above the coal being mined is removed before the coal is extracted from the earth. Coal extracted by auger shall be treated as coal from a surface mine.",
    "Coal shall be treated as produced from an underground mine if it is not produced from a surface mine.",
    "The term “United States” has the meaning given to it by paragraph (1) of section 638.",
    "The term “ton” means 2,000 pounds."]
  -- US:4131
  | .doseDuty =>
    ["There is hereby imposed a tax on any taxable vaccine sold by the manufacturer, producer, or importer thereof.",
    "The amount of the tax imposed by subsection (a) shall be 75 cents per dose of any taxable vaccine.",
    "If any taxable vaccine is described in more than 1 subparagraph of section 4132(a)(1), the amount of the tax imposed by subsection (a) on such vaccine shall be the sum of the amounts for the vaccines which are so included.",
    "The tax imposed by this section shall apply—",
    "after December 31, 1987 , and before January 1, 1993 , and",
    "during periods after the date of the enactment of the Revenue Reconciliation Act of 1993."]
  -- US:4132
  | .doseDefined =>
    ["For purposes of this subchapter—",
    "The term “taxable vaccine” means any of the following vaccines which are manufactured or produced in the United States or entered into the United States for consumption, use, or warehousing:",
    "Any vaccine containing diphtheria toxoid.",
    "Any vaccine containing tetanus toxoid.",
    "Any vaccine containing pertussis bacteria, extracted or partial cell bacteria, or specific pertussis antigens.",
    "Any vaccine against measles.",
    "Any vaccine against mumps.",
    "Any vaccine against rubella.",
    "Any vaccine containing polio virus.",
    "Any HIB vaccine.",
    "Any vaccine against hepatitis A.",
    "Any vaccine against hepatitis B.",
    "Any vaccine against chicken pox.",
    "Any vaccine against rotavirus gastroenteritis.",
    "Any conjugate vaccine against streptococcus pneumoniae.",
    "Any trivalent vaccine against influenza or any other vaccine against seasonal influenza.",
    "Any meningococcal vaccine.",
    "Any vaccine against the human papillomavirus.",
    "The term “vaccine” means any substance designed to be administered to a human being for the prevention of 1 or more diseases.",
    "The term “United States” has the meaning given such term by section 4612(a)(4).",
    "The term “importer” means the person entering the vaccine for consumption, use, or warehousing.",
    "Under regulations prescribed by the Secretary, whenever any vaccine on which tax was imposed by section 4131 is—",
    "returned (other than for resale) to the person who paid such tax, or",
    "destroyed,",
    "the Secretary shall abate such tax or allow a credit, or pay a refund (without interest), to such person equal to the tax paid under section 4131 with respect to such vaccine.",
    "Paragraph (1) shall apply to any returned or destroyed vaccine only with respect to claims filed within 6 months after the date the vaccine is returned or destroyed.",
    "No credit or refund shall be allowed or made under paragraph (1) with respect to any vaccine unless the person who paid the tax establishes that he—",
    "has repaid or agreed to repay the amount of the tax to the ultimate purchaser of the vaccine, or",
    "has obtained the written consent of such purchaser to the allowance of the credit or the making of the refund.",
    "No tax shall be imposed by section 4131 on the sale of any vaccine if tax was imposed by section 4131 on any prior sale of such vaccine and such tax is not abated, credited, or refunded.",
    "Any manufacturer, producer, or importer of a vaccine which uses such vaccine before it is sold shall be liable for the tax imposed by section 4131 in the same manner as if such vaccine were sold by such manufacturer, producer, or importer.",
    "Section 4221(a)(2) shall not apply to any vaccine shipped to a possession of the United States.",
    "In the case of a fraction of a dose, the tax imposed by section 4131 shall be the same fraction of the amount of such tax imposed by a whole dose.",
    "The provisions of subsections (a)(3) and (b)(3) of section 7652 shall not apply to any tax imposed by section 4131."]
  -- US:4161
  | .sportDuty =>
    ["There is hereby imposed on the sale of any article of sport fishing equipment by the manufacturer, producer, or importer a tax equal to 10 percent of the price for which so sold.",
    "The tax imposed by subparagraph (A) on any fishing rod or pole shall not exceed $10.",
    "In the case of an electric outboard motor, paragraph (1) shall be applied by substituting “3 percent” for “10 percent”.",
    "In the case of fishing tackle boxes, paragraph (1) shall be applied by substituting “3 percent” for “10 percent”.",
    "In the case of any sale by the manufacturer, producer, or importer of any article of sport fishing equipment, such article shall be treated as including any parts or accessories of such article sold on or in connection therewith or with the sale thereof.",
    "There is hereby imposed on the sale by the manufacturer, producer, or importer of any bow which has a peak draw weight of 30 pounds or more, a tax equal to 11 percent of the price for which so sold.",
    "There is hereby imposed on the sale by the manufacturer, producer, or importer—",
    "of any part or accessory suitable for inclusion in or attachment to a bow described in subparagraph (A), and",
    "of any quiver, broadhead, or point suitable for use with an arrow described in paragraph (2),",
    "a tax equal to 11 percent of the price for which so sold.",
    "There is hereby imposed on the first sale by the manufacturer, producer, or importer of any shaft (whether sold separately or incorporated as part of a finished or unfinished product) of a type used in the manufacture of any arrow which after its assembly—",
    "measures 18 inches overall or more in length, or",
    "measures less than 18 inches overall in length but is suitable for use with a bow described in paragraph (1)(A),",
    "a tax equal to 39 cents per shaft.",
    "Subparagraph (A) shall not apply to any shaft consisting of all natural wood with no laminations or artificial means of enhancing the spine of such shaft (whether sold separately or incorporated as part of a finished or unfinished product) of a type used in the manufacture of any arrow which after its assembly—",
    "measures 5 ⁄ 16 of an inch or less in diameter, and",
    "is not suitable for use with a bow described in paragraph (1)(A).",
    "In the case of any calendar year beginning after 2005, the 39-cent amount specified in subparagraph (A) shall be increased by an amount equal to the product of—",
    "such amount, multiplied by",
    "the cost-of-living adjustment determined under section 1(f)(3) for such calendar year, determined by substituting “2004” for “2016” in subparagraph (A)(ii) thereof.",
    "If any increase determined under clause (i) is not a multiple of 1 cent, such increase shall be rounded to the nearest multiple of 1 cent.",
    "No tax shall be imposed under this subsection with respect to any article taxable under subsection (a)."]
  -- US:4162
  | .anglingGoods =>
    ["For purposes of this part, the term “sport fishing equipment” means—",
    "fishing rods and poles (and component parts therefor),",
    "fishing reels,",
    "fly fishing lines, and other fishing lines not over 130 pounds test,",
    "fishing spears, spear guns, and spear tips,",
    "items of terminal tackle, including—",
    "leaders,",
    "artificial lures,",
    "artificial baits,",
    "artificial flies,",
    "fishing hooks,",
    "bobbers,",
    "sinkers,",
    "snaps,",
    "drayles, and",
    "swivels,",
    "but not including natural bait or any item of terminal tackle designed for use and ordinarily used on fishing lines not described in paragraph (3), and",
    "the following items of fishing supplies and accessories—",
    "fish stringers,",
    "creels,",
    "tackle boxes,",
    "bags, baskets, and other containers designed to hold fish,",
    "portable bait containers,",
    "fishing vests,",
    "landing nets,",
    "gaff hooks,",
    "fishing hook disgorgers, and",
    "dressing for fishing lines and artificial flies,",
    "fishing tip-ups and tilts,",
    "fishing rod belts, fishing rodholders, fishing harnesses, fish fighting chairs, fishing outriggers, and fishing downriggers, and",
    "electric outboard boat motors.",
    "If—",
    "the manufacturer, producer, or importer sells any article taxable under section 4161(a) to any person,",
    "the constructive sale price rules of section 4216(b) do not apply to such sale, and",
    "such person (or any other person) sells such article to a related person with respect to the manufacturer, producer, or importer,",
    "then such related person shall be liable for tax under section 4161 in the same manner as if such related person were the manufacturer of the article.",
    "If—",
    "tax is imposed on the sale of any article by reason of paragraph (1), and",
    "the related person establishes the amount of the tax which was paid on the sale described in paragraph (1)(A),",
    "the amount of the tax so paid shall be allowed as a credit against the tax imposed by reason of paragraph (1).",
    "For purposes of this subsection, the term “related person” has the meaning given such term by section 465(b)(3)(C).",
    "Except to the extent provided in regulations, rules similar to the rules of this subsection shall also apply in cases (not described in paragraph (1)) in which intermediaries or other devices are used for purposes of reducing the amount of the tax imposed by section 4161(a)."]
  -- US:4182
  | .armsExclusion =>
    ["The tax imposed by section 4181 shall not apply to any firearm on which the tax provided by section 5811 has been paid. For purposes of the preceding sentence, any firearm described in section 5811(a)(2) shall be deemed to be a firearm on which the tax provided by section 5811 has been paid.",
    "No firearms, pistols, revolvers, shells, and cartridges purchased with funds appropriated for the military department shall be subject to any tax imposed on the sale or transfer of such articles.",
    "The tax imposed by section 4181 shall not apply to any pistol, revolver, or firearm described in such section if manufactured, produced, or imported by a person who manufactures, produces, and imports less than an aggregate of 50 of such articles during the calendar year.",
    "All persons treated as a single employer for purposes of subsection (a) or (b) of section 52 shall be treated as one person for purposes of paragraph (1).",
    "Notwithstanding the provisions of sections 922(b)(5) and 923(g) of title 18, United States Code, no person holding a Federal license under chapter 44 of title 18, United States Code, shall be required to record the name, address, or other information about the purchaser of shotgun ammunition, ammunition suitable for use only in rifles generally available in commerce, or component parts for the aforesaid types of ammunition."]
  -- US:4041
  | .retailFuel =>
    ["There is hereby imposed a tax on any liquid other than gasoline (as defined in section 4083)—",
    "sold by any person to an owner, lessee, or other operator of a diesel-powered highway vehicle or a diesel-powered train for use as a fuel in such vehicle or train, or",
    "used by any person as a fuel in a diesel-powered highway vehicle or a diesel-powered train unless there was a taxable sale of such fuel under clause (i).",
    "No tax shall be imposed by this paragraph on the sale or use of any liquid if tax was imposed on such liquid under section 4081 (other than such tax at the Leaking Underground Storage Tank Trust Fund financing rate) and the tax thereon was not credited or refunded.",
    "Except as otherwise provided in this subparagraph, the rate of the tax imposed by this paragraph shall be the rate of tax specified in section 4081(a)(2)(A) on diesel fuel which is in effect at the time of such sale or use.",
    "In the case of any sale for use, or use, of diesel fuel in a train, the rate of tax imposed by this paragraph shall be—",
    "3.3 cents per gallon after December 31, 2004 , and before July 1, 2005 ,",
    "2.3 cents per gallon after June 30, 2005 , and before January 1, 2007 , and",
    "0 after December 31, 2006 .",
    "Except as provided in subclause (II), in the case of fuel sold for use or used in a use described in section 6427(b)(1) (after the application of section 6427(b)(3)), the rate of tax imposed by this paragraph shall be 7.3 cents per gallon (4.3 cents per gallon after September 30, 2028 ).",
    "No tax shall be imposed by this paragraph on any sale for use, or use, described in subparagraph (B) or (C) of section 6427(b)(2).",
    "There is hereby imposed a tax on any liquid (other than gas oil, fuel oil, or any product taxable under section 4081 (other than such tax at the Leaking Underground Storage Tank Trust Fund financing rate))—",
    "sold by any person to an owner, lessee, or other operator of a motor vehicle or motorboat for use as a fuel in such motor vehicle or motorboat, or",
    "used by any person as a fuel in a motor vehicle or motorboat unless there was a taxable sale of such liquid under clause (i).",
    "The rate of the tax imposed by this paragraph shall be—",
    "except as otherwise provided in this subparagraph, the rate of tax specified in section 4081(a)(2)(A)(i) which is in effect at the time of such sale or use,",
    "in the case of liquefied petroleum gas, 18.3 cents per energy equivalent of a gallon of gasoline,",
    "in the case of any liquid fuel (other than ethanol and methanol) derived from coal (including peat) and liquid hydrocarbons derived from biomass (as defined in section 45K(c)(3)), 24.3 cents per gallon, and",
    "in the case of liquefied natural gas, 24.3 cents per energy equivalent of a gallon of diesel.",
    "For purposes of this paragraph, the term “energy equivalent of a gallon of gasoline” means, with respect to a liquefied petroleum gas fuel, the amount of such fuel having a Btu content of 115,400 (lower heating value). For purposes of the preceding sentence, a Btu content of 115,400 (lower heating value) is equal to 5.75 pounds of liquefied petroleum gas.",
    "For purposes of this paragraph, the term “energy equivalent of a gallon of diesel” means, with respect to a liquefied natural gas fuel, the amount of such fuel having a Btu content of 128,700 (lower heating value). For purposes of the preceding sentence, a Btu content of 128,700 (lower heating value) is equal to 6.06 pounds of liquefied natural gas.",
    "There is hereby imposed a tax on compressed natural gas—",
    "sold by any person to an owner, lessee, or other operator of a motor vehicle or motorboat for use as a fuel in such motor vehicle or motorboat, or",
    "used by any person as a fuel in a motor vehicle or motorboat unless there was a taxable sale of such gas under clause (i).",
    "The rate of the tax imposed by this paragraph shall be 18.3 cents per energy equivalent of a gallon of gasoline.",
    "No tax shall be imposed by this paragraph on any sale for use, or use, described in subparagraph (B) or (C) of section 6427(b)(2) (relating to school bus and intracity transportation).",
    "For purposes of applying this title with respect to the taxes imposed by this subsection, references to any liquid subject to tax under this subsection shall be treated as including references to compressed natural gas subject to tax under this paragraph, and references to gallons shall be treated as including references to energy equivalent of a gallon of gasoline with respect to such gas.",
    "For purposes of this paragraph, the term “energy equivalent of a gallon of gasoline” means 5.66 pounds of compressed natural gas.",
    "No tax shall be imposed by subsection (a) on liquids sold for use or used in an off-highway business use.",
    "If a liquid on which no tax was imposed by reason of subparagraph (A) is used otherwise than in an off-highway business use, a tax shall be imposed by paragraph (1)(B), (2)(B), or (3)(A)(ii) of subsection (a) (whichever is appropriate) and by the corresponding provision of subsection (d)(1) (if any).",
    "For purposes of this subsection, the term “off-highway business use” has the meaning given to such term by section 6421(e)(2); except that such term shall not, for purposes of subsection (a)(1), include use in a diesel-powered train.",
    "In the case of any qualified methanol or ethanol fuel—",
    "the rate applicable under subsection (a)(2) shall be the applicable blender rate per gallon less than the otherwise applicable rate (6 cents per gallon in the case of a mixture none of the alcohol in which consists of ethanol), and",
    "subsection (d)(1) shall be applied by substituting “0.05 cent” for “0.1 cent” with respect to the sales and uses to which clause (i) applies.",
    "The term “qualified methanol or ethanol fuel” means any liquid at least 85 percent of which consists of methanol, ethanol, or other alcohol produced from coal (including peat).",
    "For purposes of subparagraph (A)(i), the applicable blender rate is—",
    "except as provided in clause (ii), 5.4 cents, and",
    "for sales or uses during calendar years 2001 through 2008, ⅒ of the blender amount applicable under section 40(h)(2) for the calendar year in which the sale or use occurs.",
    "On and after January 1, 2009 , subparagraph (A) shall not apply.",
    "There is hereby imposed a tax upon any liquid for use as a fuel other than aviation gasoline—",
    "sold by any person to an owner, lessee, or other operator of an aircraft for use in such aircraft, or",
    "used by any person in an aircraft unless there was a taxable sale of such fuel under subparagraph (A).",
    "No tax shall be imposed by this subsection on the sale or use of any liquid for use as a fuel other than aviation gasoline if tax was imposed on such liquid under section 4081 (other than such tax at the Leaking Underground Storage Tank Trust Fund financing rate) and the tax thereon was not credited or refunded.",
    "The rate of tax imposed by this subsection shall be 21.8 cents per gallon (4.3 cents per gallon with respect to any sale or use for commercial aviation).",
    "In addition to the taxes imposed by subsection (a), there is hereby imposed a tax of 0.1 cent a gallon on the sale or use of any liquid (other than liquefied petroleum gas and other than liquefied natural gas) if tax is imposed by subsection (a)(1) or (2) on such sale or use. No tax shall be imposed under the preceding sentence on the sale or use of any liquid if tax was imposed with respect to such liquid under section 4081 at the Leaking Underground Storage Tank Trust Fund financing rate.",
    "In addition to the taxes imposed by subsection (c), there is hereby imposed a tax of 0.1 cent a gallon on any liquid (other than gasoline (as defined in section 4083))—",
    "sold by any person to an owner, lessee, or other operator of an aircraft for use as a fuel in such aircraft, or",
    "used by any person as a fuel in an aircraft unless there was a taxable sale of such liquid under subparagraph (A).",
    "No tax shall be imposed by this paragraph on the sale or use of any liquid if there was a taxable sale of such liquid under section 4081.",
    "In the case of any sale for use or use after December 31, 2006 , there is hereby imposed a tax of 0.1 cent per gallon on any liquid other than gasoline (as defined in section 4083)—",
    "sold by any person to an owner, lessee, or other operator of a diesel-powered train for use as a fuel in such train, or",
    "used by any person as a fuel in a diesel-powered train unless there was a taxable sale of such fuel under subparagraph (A).",
    "No tax shall be imposed by this paragraph on the sale or use of any liquid if tax was imposed on such liquid under section 4081.",
    "The taxes imposed by this subsection shall not apply during any period during which the Leaking Underground Storage Tank Trust Fund financing rate under section 4081 does not apply.",
    "For purposes of this section, the tax imposed under this subsection shall be determined without regard to subsections (b)(1)(A), (f), (g), (h), and ( l ). The preceding sentence shall not apply with respect to subsection (g)(3) and so much of subsection (g)(1) as relates to vessels (within the meaning of section 4221(d)(3)) employed in foreign trade or trade between the United States and any of its possessions.",
    "",
    "Under regulations prescribed by the Secretary, no tax shall be imposed under this section on any liquid sold for use or used on a farm for farming purposes.",
    "For purposes of paragraph (1) of this subsection, use on a farm for farming purposes shall be determined in accordance with paragraphs (1), (2), and (3) of section 6420(c).",
    "Under regulations prescribed by the Secretary, no tax shall be imposed under this section—",
    "on any liquid sold for use or used as supplies for vessels or aircraft (within the meaning of section 4221(d)(3));",
    "with respect to the sale of any liquid for the exclusive use of any State, any political subdivision of a State, or the District of Columbia, or with respect to the use by any of the foregoing of any liquid as a fuel;",
    "upon the sale of any liquid for export, or for shipment to a possession of the United States, and in due course so exported or shipped;",
    "with respect to the sale of any liquid to a nonprofit educational organization for its exclusive use, or with respect to the use by a nonprofit educational organization of any liquid as a fuel; and",
    "with respect to the sale of any liquid to a qualified blood collector organization (as defined in section 7701(a)(49)) for such organization’s exclusive use in the collection, storage, or transportation of blood.",
    "For purposes of paragraph (4), the term “nonprofit educational organization” means an educational organization described in section 170(b)(1)(A)(ii) which is exempt from income tax under section 501(a). The term also includes a school operated as an activity of an organization described in section 501(c)(3) which is exempt from income tax under section 501(a), if such school normally maintains a regular faculty and curriculum and normally has a regularly enrolled body of pupils or students in attendance at the place where its educational activities are regularly carried on.",
    "Under regulations prescribed by the Secretary, no tax shall be imposed under this section on any liquid sold for use or used by an aircraft museum in an aircraft or vehicle owned by such museum and used exclusively for purposes set forth in paragraph (2)(C).",
    "For purposes of this subsection, the term “aircraft museum” means an organization—",
    "described in section 501(c)(3) which is exempt from income tax under section 501(a),",
    "operated as a museum under charter by a State or the District of Columbia, and",
    "operated exclusively for the procurement, care, and exhibition of aircraft of the type used for combat or transport in World War II.",
    "",
    "The taxes imposed by this section shall apply with respect to liquids sold at retail by the United States, or by any agency or instrumentality of the United States, unless sales by such agency or instrumentality are by statute specifically exempted from such taxes.",
    "",
    "No tax shall be imposed under this section on any liquid sold for use in, or used in, a helicopter or a fixed-wing aircraft for purposes of providing transportation with respect to which the requirements of subsection (f) or (g) of section 4261 are met.",
    "In the case of the sale or use of any partially exempt methanol or ethanol fuel the rate of the tax imposed by subsection (a)(2) shall be—",
    "after September 30, 1997 , and before October 1, 2028 —",
    "in the case of fuel none of the alcohol in which consists of ethanol, 9.15 cents per gallon, and",
    "in any other case, 11.3 cents per gallon, and",
    "after September 30, 2028 —",
    "in the case of fuel none of the alcohol in which consists of ethanol, 2.15 cents per gallon, and",
    "in any other case, 4.3 cents per gallon.",
    "The term “partially exempt methanol or ethanol fuel” means any liquid at least 85 percent of which consists of methanol, ethanol, or other alcohol produced from natural gas."]
  -- US:4042
  | .waterwayFuel =>
    ["There is hereby imposed a tax on any liquid used during any calendar quarter by any person as a fuel in a vessel in commercial waterway transportation.",
    "The rate of the tax imposed by subsection (a) is the sum of—",
    "the Inland Waterways Trust Fund financing rate, and",
    "the Leaking Underground Storage Tank Trust Fund financing rate.",
    "For purposes of paragraph (1)—",
    "The Inland Waterways Trust Fund financing rate is 29 cents per gallon.",
    "The Leaking Underground Storage Tank Trust Fund financing rate is 0.1 cent per gallon.",
    "The Leaking Underground Storage Tank Trust Fund financing rate under paragraph (2)(B) shall not apply to the use of any fuel if tax was imposed with respect to such fuel under section 4041(d) or 4081 at the Leaking Underground Storage Tank Trust Fund financing rate.",
    "The Leaking Underground Storage Tank Trust Fund financing rate under paragraph (2)(B) shall not apply during any period during which the Leaking Underground Storage Tank Trust Fund financing rate under section 4081 does not apply.",
    "The tax imposed by subsection (a) shall not apply with respect to any vessel designed primarily for use on the high seas which has a draft of more than 12 feet.",
    "The tax imposed by subsection (a) shall not apply with respect to any vessel used primarily for the transportation of persons.",
    "Subparagraph (B) of subsection (d)(1) shall not apply with respect to use by a State or political subdivision thereof.",
    "The tax imposed by subsection (a) shall not apply with respect to use for movement by tug of exclusively LASH (Lighter-aboard-ship) and SEABEE ocean-going barges released by their ocean-going carriers solely to pick up or deliver international cargoes.",
    "For purposes of this section—",
    "The term “commercial waterway transportation” means any use of a vessel on any inland or intracoastal waterway of the United States—",
    "in the business of transporting property for compensation or hire, or",
    "in transporting property in the business of the owner, lessee, or operator of the vessel (other than fish or other aquatic animal life caught on the voyage).",
    "The term “inland or intracoastal waterway of the United States” means any inland or intracoastal waterway of the United States which is described in section 206 of the Inland Waterways Revenue Act of 1978.",
    "The term “person” includes the United States, a State, a political subdivision of a State, or any agency or instrumentality of any of the foregoing.",
    "The date for filing the return of the tax imposed by this section for any calendar quarter shall be the last day of the first month following such quarter."]
  -- US:4043
  | .fractionalFuel =>
    ["There is hereby imposed a tax on any liquid used (during any calendar quarter by any person) in a fractional program aircraft as fuel—",
    "for the transportation of a qualified fractional owner with respect to the fractional ownership aircraft program of which such aircraft is a part, or",
    "with respect to the use of such aircraft on account of such a qualified fractional owner, including use in deadhead service.",
    "The rate of tax imposed by subsection (a) is 14.1 cents per gallon.",
    "For purposes of this section—",
    "The term “fractional program aircraft” means, with respect to any fractional ownership aircraft program, any aircraft which—",
    "is listed as a fractional program aircraft in the management specifications issued to the manager of such program by the Federal Aviation Administration under subpart K of part 91 of title 14, Code of Federal Regulations, and",
    "is registered in the United States.",
    "The term “fractional ownership aircraft program” means a program under which—",
    "a single fractional ownership program manager provides fractional ownership program management services on behalf of the fractional owners,",
    "there are 1 or more fractional owners per fractional program aircraft, with at least 1 fractional program aircraft having more than 1 owner,",
    "with respect to at least 2 fractional program aircraft, none of the ownership interests in such aircraft are—",
    "less than the minimum fractional ownership interest, or",
    "held by the program manager referred to in subparagraph (A),",
    "there exists a dry-lease aircraft exchange arrangement among all of the fractional owners, and",
    "there are multi-year program agreements covering the fractional ownership, fractional ownership program management services, and dry-lease aircraft exchange aspects of the program.",
    "The term “qualified fractional owner” means any fractional owner which has a minimum fractional ownership interest in at least one fractional program aircraft.",
    "The term “minimum fractional ownership interest” means, with respect to each type of aircraft—",
    "a fractional ownership interest equal to or greater than 1/16 of at least 1 subsonic, fixed wing, or powered lift aircraft, or",
    "a fractional ownership interest equal to or greater than 1/32 of at least 1 rotorcraft aircraft.",
    "The term “fractional ownership interest” means—",
    "the ownership of an interest in a fractional program aircraft,",
    "the holding of a multi-year leasehold interest in a fractional program aircraft, or",
    "the holding of a multi-year leasehold interest which is convertible into an ownership interest in a fractional program aircraft.",
    "The term “fractional owner” means any person owning any interest (including the entire interest) in a fractional program aircraft.",
    "The term “dry-lease aircraft exchange” means an agreement, documented by the written program agreements, under which the fractional program aircraft are available, on an as needed basis without crew, to each fractional owner.",
    "For purposes of subsection (a), a fractional program aircraft shall not be considered to be used for the transportation of a qualified fractional owner, or on account of such qualified fractional owner, when it is used for flight demonstration, maintenance, or crew training.",
    "A fractional program aircraft shall not be considered to be used on account of a qualified fractional owner when it is used in deadhead service and a person other than a qualified fractional owner is separately charged for such service.",
    "This section shall not apply to liquids used as a fuel in an aircraft after September 30, 2028 ."]
  -- US:4101
  | .mandatoryFuelNumber =>
    ["Every person required by the Secretary to register under this section with respect to the tax imposed by section 4041(a) or 4081, every person producing or importing biodiesel (as defined in section 40A(d)(1)) or alcohol (as defined in section 6426(b)(4)(A)), every person producing or importing sustainable aviation fuel (as defined in section 40B), every person producing a fuel eligible for the clean fuel production credit (pursuant to section 45Z), and every person producing second generation biofuel (as defined in section 40(b)(6)(E)) shall register with the Secretary at such time, in such form and manner, and subject to such terms and conditions, as the Secretary may by regulations prescribe. A registration under this section may be used only in accordance with regulations prescribed under this section.",
    "The Secretary shall require registration by any person which—",
    "operates a terminal or refinery within a foreign trade zone or within a customs bonded storage facility, or",
    "holds an inventory position with respect to a taxable fuel in such a terminal.",
    "Every operator of a vessel required by the Secretary to register under this section shall display proof of registration through an identification device prescribed by the Secretary on each vessel used by such operator to transport any taxable fuel.",
    "The Secretary shall require registration by any person which—",
    "extends credit by credit card to any ultimate purchaser described in subparagraph (C) or (D) of section 6416(b)(2) for the purchase of taxable fuel upon which tax has been imposed under section 4041 or 4081, and",
    "does not collect the amount of such tax from such ultimate purchaser.",
    "Under regulations prescribed by the Secretary, a person (other than a corporation the stock of which is regularly traded on an established securities market) shall be required to reregister under this section if after a transaction (or series of related transactions) more than 50 percent of ownership interests in, or assets of, such person are held by persons other than persons (or persons related thereto) who held more than 50 percent of such interests or assets before the transaction (or series of related transactions).",
    "Under regulations prescribed by the Secretary, the Secretary may require, as a condition of permitting any person to be registered under subsection (a), that such person—",
    "give a bond in such sum as the Secretary determines appropriate, and",
    "agree to the imposition of a lien—",
    "on such property (or rights to property) of such person used in the trade or business for which the registration is sought, or",
    "with the consent of such person, on any other property (or rights to property) of such person as the Secretary determines appropriate.",
    "Rules similar to the rules of section 6323 shall apply to the lien imposed pursuant to this paragraph.",
    "If a lien is imposed pursuant to paragraph (1), the Secretary shall issue a certificate of discharge or a release of such lien in connection with a transfer of the property if there is furnished to the Secretary (and accepted by him) a bond in such sum as the Secretary determines appropriate or the transferor agrees to the imposition of a substitute lien under paragraph (1)(B) in such sum as the Secretary determines appropriate. The Secretary shall respond to any request to discharge or release a lien imposed pursuant to paragraph (1) in connection with a transfer of property not later than 90 days after the date the request for such a discharge or release is made.",
    "Rules similar to the rules of section 4222(c) shall apply to registration under this section.",
    "The Secretary may require—",
    "information reporting by any person registered under this section, and",
    "information reporting by such other persons as the Secretary deems necessary to carry out this part.",
    "Any person who is required to report under this subsection and who has 25 or more reportable transactions in a month shall file such report in electronic format."]
  -- US:4103
  | .officerFuelDuty =>
    ["In any case in which there is a willful failure to pay the tax imposed by section 4041(a)(1) or 4081, each person—",
    "who is an officer, employee, or agent of the taxpayer who is under a duty to assure the payment of such tax and who willfully fails to perform such duty, or",
    "who willfully causes the taxpayer to fail to pay such tax,",
    "shall be jointly and severally liable with the taxpayer for the tax to which such failure relates."]
  -- US:4104
  | .benefitFuelReport =>
    ["The Secretary shall require any person claiming tax benefits—",
    "under the provisions of sections 34, 40, and 40A, to file a return at the time such person claims such benefits (in such manner as the Secretary may prescribe), and",
    "under the provisions of section 4041(b)(2), 6426, or 6427(e) to file a quarterly return (in such manner as the Secretary may prescribe).",
    "Any return filed under this section shall provide such information relating to such benefits and the coordination of such benefits as the Secretary may require to ensure the proper administration and use of such benefits.",
    "With respect to any person described in subsection (a) and subject to registration requirements under this title, rules similar to rules of section 4222(c) shall apply with respect to any requirement under this section."]
  -- US:4105
  | .exchangedFuel =>
    ["In a two-party exchange, the delivering person shall not be liable for the tax imposed under section 4081(a)(1)(A)(ii).",
    "The term “two-party exchange” means a transaction, other than a sale, in which taxable fuel is transferred from a delivering person registered under section 4101 as a taxable fuel registrant to a receiving person who is so registered where all of the following occur:",
    "The transaction includes a transfer from the delivering person, who holds the inventory position for taxable fuel in the terminal as reflected in the records of the terminal operator.",
    "The exchange transaction occurs before or contemporaneous with completion of removal across the rack from the terminal by the receiving person.",
    "The terminal operator in its books and records treats the receiving person as the person that removes the product across the terminal rack for purposes of reporting the transaction to the Secretary.",
    "The transaction is the subject of a written contract."]
  -- US:4081
  | .terminalImposition =>
    ["There is hereby imposed a tax at the rate specified in paragraph (2) on—",
    "the removal of a taxable fuel from any refinery,",
    "the removal of a taxable fuel from any terminal,",
    "the entry into the United States of any taxable fuel for consumption, use, or warehousing, and",
    "the sale of a taxable fuel to any person who is not registered under section 4101 unless there was a prior taxable removal or entry of such fuel under clause (i), (ii), or (iii).",
    "The tax imposed by this paragraph shall not apply to any removal or entry of a taxable fuel transferred in bulk by pipeline or vessel to a terminal or refinery if the person removing or entering the taxable fuel, the operator of such pipeline or vessel (except as provided in clause (ii)), and the operator of such terminal or refinery are registered under section 4101.",
    "For purposes of clause (i), a vessel operator is not required to be registered with respect to the entry of a taxable fuel transferred in bulk by a vessel described in section 4042(c)(1).",
    "The rate of the tax imposed by this section is—",
    "in the case of gasoline other than aviation gasoline, 18.3 cents per gallon,",
    "in the case of aviation gasoline, 19.3 cents per gallon, and",
    "in the case of diesel fuel or kerosene, 24.3 cents per gallon.",
    "The rates of tax specified in subparagraph (A) shall each be increased by 0.1 cent per gallon. The increase in tax under this subparagraph shall in this title be referred to as the Leaking Underground Storage Tank Trust Fund financing rate.",
    "In the case of kerosene which is removed from any refinery or terminal directly into the fuel tank of an aircraft for use in aviation, the rate of tax under subparagraph (A)(iii) shall be—",
    "in the case of use for commercial aviation by a person registered for such use under section 4101, 4.3 cents per gallon, and",
    "in the case of use for aviation not described in clause (i), 21.8 cents per gallon.",
    "In the case of diesel-water fuel emulsion at least 14 percent of which is water and with respect to which the emulsion additive is registered by a United States manufacturer with the Environmental Protection Agency pursuant to section 211 of the Clean Air Act (as in effect on March 31, 2003 ), subparagraph (A)(iii) shall be applied by substituting “19.7 cents” for “24.3 cents”. The preceding sentence shall not apply to the removal, sale, or use of diesel-water fuel emulsion unless the person so removing, selling, or using such fuel is registered under section 4101.",
    "For purposes of paragraph (2)(C), a refueler truck, tanker, or tank wagon shall be treated as part of a terminal if—",
    "such terminal is located within an airport,",
    "any kerosene which is loaded in such truck, tanker, or wagon at such terminal is for delivery only into aircraft at the airport in which such terminal is located,",
    "such truck, tanker, or wagon meets the requirements of subparagraph (B) with respect to such terminal, and",
    "except in the case of exigent circumstances identified by the Secretary in regulations, no vehicle registered for highway use is loaded with kerosene at such terminal.",
    "A refueler truck, tanker, or tank wagon meets the requirements of this subparagraph with respect to a terminal if such truck, tanker, or wagon—",
    "has storage tanks, hose, and coupling equipment designed and used for the purposes of fueling aircraft,",
    "is not registered for highway use, and",
    "is operated by—",
    "the terminal operator of such terminal, or",
    "a person that makes a daily accounting to such terminal operator of each delivery of fuel from such truck, tanker, or wagon.",
    "The Secretary shall require under section 4101(d) reporting by such terminal operator of—",
    "any information obtained under subparagraph (B)(iii)(II), and",
    "any similar information maintained by such terminal operator with respect to deliveries of fuel made by trucks, tankers, or wagons operated by such terminal operator.",
    "For purposes of paragraph (2)(C), in the case of any kerosene treated as removed from a terminal by reason of this paragraph—",
    "the rate of tax specified in paragraph (2)(C)(i) in the case of use described in such paragraph shall apply if such terminal is located within a secured area of an airport, and",
    "the rate of tax specified in paragraph (2)(C)(ii) shall apply in all other cases.",
    "For purposes of paragraph (2)(C)(i), the person who uses the fuel for commercial aviation shall pay the tax imposed under such paragraph. For purposes of the preceding sentence, fuel shall be treated as used when such fuel is removed into the fuel tank.",
    "There is hereby imposed a tax at the rate determined under subsection (a) on taxable fuel removed or sold by the blender thereof.",
    "If—",
    "tax is imposed on the removal or sale of a taxable fuel by reason of paragraph (1), and",
    "the blender establishes the amount of the tax paid with respect to such fuel by reason of subsection (a),",
    "the amount of the tax so paid shall be allowed as a credit against the tax imposed by reason of paragraph (1).",
    "If any person separates the taxable fuel from a diesel-water fuel emulsion on which tax was imposed under subsection (a) at a rate determined under subsection (a)(2)(D) (or with respect to which a credit or payment was allowed or made by reason of section 6427), such person shall be treated as the refiner of such taxable fuel. The amount of tax imposed on any removal of such fuel by such person shall be reduced by the amount of tax imposed (and not credited or refunded) on any prior removal or entry of such fuel.",
    "The rates of tax specified in clauses (i) and (iii) of subsection (a)(2)(A) shall be 4.3 cents per gallon after September 30, 2028 .",
    "The rates of tax specified in subsection (a)(2)(A)(ii) and (a)(2)(C)(ii) shall be 4.3 cents per gallon—",
    "after December 31, 1996 , and before the date which is 7 days after the date of the enactment of the Airport and Airway Trust Fund Tax Reinstatement Act of 1997, and",
    "after September 30, 2028 .",
    "The Leaking Underground Storage Tank Trust Fund financing rate under subsection (a)(2) shall apply after September 30, 1997 , and before October 1, 2028 .",
    "Under regulations prescribed by the Secretary, if any person who paid the tax imposed by this section with respect to any taxable fuel establishes to the satisfaction of the Secretary that a prior tax was paid (and not credited or refunded) with respect to such taxable fuel, then an amount equal to the tax paid by such person shall be allowed as a refund (without interest) to such person in the same manner as if it were an overpayment of tax imposed by this section."]
  -- US:4082
  | .dieselRelief =>
    ["The tax imposed by section 4081 shall not apply to diesel fuel and kerosene—",
    "which the Secretary determines is destined for a nontaxable use,",
    "which is indelibly dyed by mechanical injection in accordance with regulations which the Secretary shall prescribe, and",
    "which meets such marking requirements (if any) as may be prescribed by the Secretary in regulations.",
    "Such regulations shall allow an individual choice of dye color approved by the Secretary or chosen from any list of approved dye colors that the Secretary may publish.",
    "For purposes of this section, the term “nontaxable use” means—",
    "any use which is exempt from the tax imposed by section 4041(a)(1) other than by reason of a prior imposition of tax,",
    "any use in a train, and",
    "any use described in section 4041(a)(1)(C)(iii)(II).",
    "The term “nontaxable use” does not include the use of kerosene in an aircraft and such term shall not include any use described in section 6421(e)(2)(C).",
    "Paragraph (2) of subsection (a) shall not apply with respect to any diesel fuel and kerosene—",
    "removed, entered, or sold in a State for ultimate sale or use in an area of such State during the period such area is exempted from the fuel dyeing requirements under subsection (i) of section 211 of the Clean Air Act (as in effect on the date of the enactment of this subsection) by the Administrator of the Environmental Protection Agency under paragraph (4) of such subsection (i) (as so in effect), and",
    "the use of which is certified pursuant to regulations issued by the Secretary.",
    "Subsection (a)(2) shall not apply to kerosene—",
    "received by pipeline or vessel for use by the person receiving the kerosene in the manufacture or production of any substance (other than gasoline, diesel fuel, or special fuels referred to in section 4041), or",
    "to the extent provided in regulations, removed or entered—",
    "for such a use by the person removing or entering the kerosene, or",
    "for resale by such person for such a use by the purchaser,",
    "but only if the person receiving, removing, or entering the kerosene and such purchaser (if any) are registered under section 4101 with respect to the tax imposed by section 4081.",
    "To the extent provided in regulations, subsection (a)(2) shall not apply to kerosene received by a wholesale distributor of kerosene if such distributor—",
    "is registered under section 4101 with respect to the tax imposed by section 4081 on kerosene, and",
    "sells kerosene exclusively to ultimate vendors described in section 6427( l )(5)(B) with respect to kerosene.",
    "In the case of kerosene (other than kerosene with respect to which tax is imposed under section 4043) which is exempt from the tax imposed by section 4041(c) (other than by reason of a prior imposition of tax) and which is removed from any refinery or terminal directly into the fuel tank of an aircraft—",
    "the rate of tax under section 4081(a)(2)(A)(iii) shall be zero, and",
    "if such aircraft is employed in foreign trade or trade between the United States and any of its possessions, the increase in such rate under section 4081(a)(2)(B) shall be zero.",
    "For purposes of this subsection, any removal described in section 4081(a)(3)(A) shall be treated as a removal from a terminal but only if such terminal is located within a secure area of an airport.",
    "Subsection (a) shall not apply to the tax imposed under section 4081 at the Leaking Underground Storage Tank Trust Fund financing rate.",
    "Paragraph (1) shall not apply with respect to any fuel if the Secretary determines that such fuel is destined for export or for use by the purchaser as supplies for vessels (within the meaning of section 4221(d)(3)) employed in foreign trade or trade between the United States and any of its possessions.",
    "The Secretary shall prescribe such regulations as may be necessary to carry out this section, including regulations requiring the conspicuous labeling of retail diesel fuel and kerosene pumps and other delivery facilities to assure that persons are aware of which fuel is available only for nontaxable uses.",
    "For tax on train and certain bus uses of fuel purchased tax-free, see subsections (a)(1) and (d)(3) of section 4041."]
  -- US:4083
  | .fuelClasses =>
    ["For purposes of this subpart—",
    "The term “taxable fuel” means—",
    "gasoline,",
    "diesel fuel, and",
    "kerosene.",
    "The term “gasoline”—",
    "includes any gasoline blend, other than qualified methanol or ethanol fuel (as defined in section 4041(b)(2)(B)), partially exempt methanol or ethanol fuel (as defined in section 4041(m)(2)), or a denatured alcohol, and",
    "includes, to the extent prescribed in regulations—",
    "any gasoline blend stock, and",
    "any product commonly used as an additive in gasoline (other than alcohol).",
    "For purposes of subparagraph (B)(i), the term “gasoline blend stock” means any petroleum product component of gasoline.",
    "The term “diesel fuel” means—",
    "any liquid (other than gasoline) which is suitable for use as a fuel in a diesel-powered highway vehicle, or a diesel-powered train,",
    "transmix, and",
    "diesel fuel blend stocks identified by the Secretary.",
    "For purposes of subparagraph (A), the term “transmix” means a byproduct of refined products pipeline operations created by the mixing of different specification products during pipeline transportation.",
    "For purposes of this subpart, the term “commercial aviation” means any use of an aircraft in a business of transporting persons or property for compensation or hire by air, unless properly allocable to any transportation exempt from the taxes imposed by sections 4261 and 4271 by reason of section 4281 or 4282 or by reason of subsection (h) or (i) of section 4261. Such term shall not include the use of any aircraft before October 1, 2028 , if tax is imposed under section 4043 with respect to the fuel consumed in such use or if no tax is imposed on such use under section 4043 by reason of subsection (c)(5) thereof.",
    "If any person uses taxable fuel (other than in the production of taxable fuels or special fuels referred to in section 4041), such use shall for the purposes of this chapter be considered a removal.",
    "In addition to the authority otherwise granted by this title, the Secretary may in administering compliance with this subpart, section 4041, and penalties and other administrative provisions related thereto—",
    "enter any place at which taxable fuel is produced or is stored (or may be stored) for purposes of—",
    "examining the equipment used to determine the amount or composition of such fuel and the equipment used to store such fuel,",
    "taking and removing samples of such fuel, and",
    "inspecting any books and records and any shipping papers pertaining to such fuel, and",
    "detain, for the purposes referred in subparagraph (A), any container which contains or may contain any taxable fuel.",
    "The Secretary may establish inspection sites for purposes of carrying out the Secretary’s authority under paragraph (1)(B).",
    "The penalty provided by section 7342 shall apply to any refusal to admit entry or other refusal to permit an action by the Secretary authorized by paragraph (1), except that section 7342 shall be applied by substituting “$1,000” for “$500” for each such refusal.",
    "For additional assessable penalty for the refusal to admit entry or other refusal to permit an action by the Secretary authorized by paragraph (1), see section 6717."]
  -- US:4084
  | .userRecovery =>
    ["For provisions to relieve farmers from excise tax in the case of gasoline used on the farm for farming purposes, see section 6420.",
    "For provisions to relieve purchasers of gasoline from excise tax in the case of gasoline used for certain nonhighway purposes, used by local transit systems, or sold for certain exempt purposes, see section 6421.",
    "For provisions to relieve purchasers from excise tax in the case of taxable fuel not used for taxable purposes, see section 6427."]
  -- US:4611
  | .oilCharge =>
    ["There is hereby imposed a tax at the rate specified in subsection (c) on—",
    "crude oil received at a United States refinery, and",
    "petroleum products entered into the United States for consumption, use, or warehousing.",
    "If—",
    "any domestic crude oil is used in or exported from the United States, and",
    "before such use or exportation, no tax was imposed on such crude oil under subsection (a),",
    "then a tax at the rate specified in subsection (c) is hereby imposed on such crude oil.",
    "Paragraph (1) shall not apply to any use of crude oil for extracting oil or natural gas on the premises where such crude oil was produced.",
    "The rate of the taxes imposed by this section is the sum of—",
    "the Hazardous Substance Superfund financing rate, and",
    "the Oil Spill Liability Trust Fund financing rate.",
    "For purposes of paragraph (1)—",
    "the Hazardous Substance Superfund financing rate is 16.4 cents a barrel, and",
    "the Oil Spill Liability Trust Fund financing rate is—",
    "in the case of crude oil received or petroleum products entered before January 1, 2017 , 8 cents a barrel, and",
    "in the case of crude oil received or petroleum products entered after December 31, 2016 , 9 cents a barrel.",
    "In the case of a year beginning after 2023, the amount in paragraph (2)(A) shall be increased by an amount equal to—",
    "such amount, multiplied by",
    "the cost-of-living adjustment determined under section 1(f)(3) for the calendar year, determined by substituting “calendar year 2022” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
    "If any amount as adjusted under subparagraph (A) is not a multiple of $0.01, such amount shall be rounded to the next lowest multiple of $0.01.",
    "The tax imposed by subsection (a)(1) shall be paid by the operator of the United States refinery.",
    "The tax imposed by subsection (a)(2) shall be paid by the person entering the product for consumption, use, or warehousing.",
    "The tax imposed by subsection (b) shall be paid by the person using or exporting the crude oil, as the case may be.",
    "",
    "Except as provided in paragraph (2), the Oil Spill Liability Trust Fund financing rate under subsection (c) shall apply on and after April 1, 2006 , or if later, the date which is 30 days after the last day of any calendar quarter for which the Secretary estimates that, as of the close of that quarter, the unobligated balance in the Oil Spill Liability Trust Fund is less than $2,000,000,000.",
    "The Oil Spill Liability Trust Fund financing rate shall not apply after December 31, 2025 ."]
  -- US:4612
  | .oilCredit =>
    ["For purposes of this subchapter—",
    "The term “crude oil” includes crude oil condensates and natural gasoline.",
    "The term “domestic crude oil” means any crude oil produced from a well located in the United States.",
    "The term “petroleum product” includes crude oil.",
    "The term “United States” means the 50 States, the District of Columbia, the Commonwealth of Puerto Rico, any possession of the United States, the Commonwealth of the Northern Mariana Islands, and the Trust Territory of the Pacific Islands.",
    "The principles of section 638 shall apply for purposes of the term “United States”.",
    "The term “United States” includes any foreign trade zone of the United States.",
    "The term “United States refinery” means any facility in the United States at which crude oil is refined.",
    "In the case of any United States refinery which produces natural gasoline from natural gas, the gasoline so produced shall be treated as received at such refinery at the time so produced.",
    "The term “premises” has the same meaning as when used for purposes of determining gross income from the property under section 613.",
    "The term “barrel” means 42 United States gallons.",
    "In the case of a fraction of a barrel, the tax imposed by section 4611 shall be the same fraction of the amount of such tax imposed on a whole barrel.",
    "No tax shall be imposed by section 4611 with respect to any petroleum product if the person who would be liable for such tax establishes that a prior tax imposed by such section has been imposed with respect to such product.",
    "Under regulations prescribed by the Secretary, if an operator of a United States refinery—",
    "removes crude oil from a pipeline, and",
    "returns a portion of such crude oil into a stream of other crude oil in the same pipeline,",
    "there shall be allowed as a credit against the tax imposed by section 4611 to such operator an amount equal to the product of the rate of tax imposed by section 4611 on the crude oil so removed by such operator and the number of barrels of crude oil returned by such operator to such pipeline. Any crude oil so returned shall be treated for purposes of this subchapter as crude oil on which no tax has been imposed by section 4611.",
    "There shall be allowed as a credit against so much of the tax imposed by section 4611 as is attributable to the Oil Spill Liability Trust Fund financing rate for any period an amount equal to the excess of—",
    "the sum of—",
    "the aggregate amounts paid by the taxpayer before January 1, 1987 , into the Deepwater Port Liability Trust Fund and the Offshore Oil Pollution Compensation Fund, and",
    "the interest accrued on such amounts before such date, over",
    "the amount of such payments taken into account under this subsection for all prior periods.",
    "The preceding sentence shall also apply to amounts paid by the taxpayer into the Trans-Alaska Pipeline Liability Fund to the extent of amounts transferred from such Fund into the Oil Spill Liability Trust Fund. For purposes of this subsection, all taxpayers which would be members of the same affiliated group (as defined in section 1504(a)) if section 1504(a)(2) were applied by substituting “100 percent” for “80 percent” shall be treated as 1 taxpayer.",
    "For purposes of section 38, the current year business credit shall include the credit determined under this subsection.",
    "The credit determined under this subsection for any taxable year is an amount equal to the aggregate credit which would be allowed to the taxpayer under subsection (d) for amounts paid into the Trans-Alaska Pipeline Liability Fund had the Oil Spill Liability Trust Fund financing rate not ceased to apply.",
    "The amount of the credit determined under this subsection for any taxable year with respect to any taxpayer shall not exceed the excess of—",
    "the amount determined under clause (ii), over",
    "the aggregate amount of the credit determined under this subsection for prior taxable years with respect to such taxpayer.",
    "The amount determined under this clause with respect to any taxpayer is the excess of—",
    "the aggregate amount of credit which would have been allowed under subsection (d) to the taxpayer for periods before the termination date specified in section 4611(f)(1), if amounts in the Trans-Alaska Pipeline Liability Fund which are actually transferred into the Oil Spill Liability Fund were transferred on January 1, 1990 , and the Oil Spill Liability Trust Fund financing rate did not terminate before such termination date, over",
    "the aggregate amount of the credit allowed under subsection (d) to the taxpayer.",
    "The Secretary shall from time to time transfer from the Oil Spill Liability Trust Fund to the general fund of the Treasury amounts equal to the credits allowed by reason of this subsection.",
    "Transfers may be made under subparagraph (A) only to the extent that the unobligated balance of the Oil Spill Liability Trust Fund exceeds $1,000,000,000. If any transfer is not made by reason of the preceding sentence, such transfer shall be made as soon as permitted under such sentence.",
    "No portion of the unused business credit for any taxable year which is attributable to the credit determined under this subsection may be carried to a taxable year beginning on or before the date of the enactment of this paragraph.",
    "The provisions of subsections (a)(3) and (b)(3) of section 7652 shall not apply to any tax imposed by section 4611."]
  -- US:4661
  | .industrialLevy =>
    ["There is hereby imposed a tax on any taxable chemical sold by the manufacturer, producer, or importer thereof.",
    "The amount of tax imposed by subsection (a) shall be determined in accordance with the following table: In the case of: The tax is the following amount per ton: Acetylene $9.74 Benzene 9.74 Butane 9.74 Butylene 9.74 Butadiene 9.74 Ethylene 9.74 Methane 6.88 Napthalene 9.74 Propylene 9.74 Toluene 9.74 Xylene 9.74 Ammonia 5.28 Antimony 8.90 Antimony trioxide 7.50 Arsenic 8.90 Arsenic trioxide 6.82 Barium sulfide 4.60 Bromine 8.90 Cadmium 8.90 Chlorine 5.40 Chromium 8.90 Chromite 3.04 Potassium dichromate 3.38 Sodium dichromate 3.74 Cobalt 8.90 Cupric sulfate 3.74 Cupric oxide 7.18 Cuprous oxide 7.94 Hydrochloric acid 0.58 Hydrogen fluoride 8.46 Lead oxide 8.28 Mercury 8.90 Nickel 8.90 Phosphorus 8.90 Stannous chloride 5.70 Stannic chloride 4.24 Zinc chloride 4.44 Zinc sulfate 3.80 Potassium hydroxide 0.44 Sodium hydroxide 0.56 Sulfuric acid 0.52 Nitric acid 0.48.",
    "No tax shall be imposed by this section after December 31, 2031 ."]
  -- US:4662
  | .industrialUses =>
    ["For purposes of this subchapter—",
    "Except as provided in subsection (b), the term “taxable chemical” means any substance—",
    "which is listed in the table under section 4661(b), and",
    "which is manufactured or produced in the United States or entered into the United States for consumption, use, or ware­housing.",
    "The term “United States” has the meaning given such term by section 4612(a)(4).",
    "The term “importer” means the person entering the taxable chemical for consumption, use, or warehousing.",
    "The term “ton” means 2,000 pounds. In the case of any taxable chemical which is a gas, the term “ton” means the amount of such gas in cubic feet which is the equivalent of 2,000 pounds on a molecular weight basis.",
    "In the case of a fraction of a ton, the tax imposed by section 4661 shall be the same fraction of the amount of such tax imposed on a whole ton.",
    "For purposes of this subchapter—",
    "Under regulations prescribed by the Secretary, methane or butane shall be treated as a taxable chemical only if it is used otherwise than as a fuel or in the manufacture or production of any motor fuel, diesel fuel, aviation fuel, or jet fuel (and, for purposes of section 4661(a), the person so using it shall be treated as the manufacturer thereof).",
    "In the case of nitric acid, sulfuric acid, ammonia, or methane used to produce ammonia which is a qualified fertilizer substance, no tax shall be imposed under section 4661(a).",
    "For purposes of this section, the term “qualified fertilizer substance” means any substance—",
    "used in a qualified fertilizer use by the manufacturer, producer, or importer,",
    "sold for use by any purchaser in a qualified fertilizer use, or",
    "sold for resale by any purchaser for use, or resale for ultimate use, in a qualified fertilizer use.",
    "The term “qualified fertilizer use” means any use in the manufacture or production of fertilizer or for direct application as a fertilizer.",
    "For purposes of section 4661(a), if no tax was imposed by such section on the sale or use of any chemical by reason of subparagraph (A), the first person who sells or uses such chemical other than in a sale or use described in subparagraph (A) shall be treated as the manufacturer of such chemical.",
    "In the case of sulfuric acid produced solely as a byproduct of and on the same site as air pollution control equipment, no tax shall be imposed under section 4661.",
    "For purposes of this subchapter, the term “taxable chemical” shall not include any substance to the extent derived from coal.",
    "In the case of any chemical described in subparagraph (D) which is a qualified fuel substance, no tax shall be imposed under section 4661(a).",
    "For purposes of this section, the term “qualified fuel substance” means any substance—",
    "used in a qualified fuel use by the manufacturer, producer, or importer,",
    "sold for use by any purchaser in a qualified fuel use, or",
    "sold for resale by any purchaser for use, or resale for ultimate use, in a qualified fuel use.",
    "For purposes of this subsection, the term “qualified fuel use” means—",
    "any use in the manufacture or production of any motor fuel, diesel fuel, aviation fuel, or jet fuel, or",
    "any use as such a fuel.",
    "For purposes of this subsection, the chemicals described in this subparagraph are acetylene, benzene, butylene, butadiene, ethylene, naphthalene, propylene, toluene, and xylene.",
    "For purposes of section 4661(a), if no tax was imposed by such section on the sale or use of any chemical by reason of subparagraph (A), the first person who sells or uses such chemical other than in a sale or use described in subparagraph (A) shall be treated as the manufacturer of such chemical.",
    "No tax shall be imposed under section 4661(a) on any taxable chemical described in subparagraph (B) by reason of the transitory presence of such chemical during any process of smelting, refining, or otherwise extracting any substance not subject to tax under section 4661(a).",
    "The chemicals described in this subparagraph are—",
    "barium sulfide, cupric sulfate, cupric oxide, cuprous oxide, lead oxide, zinc chloride, and zinc sulfate, and",
    "any solution or mixture containing any chemical described in clause (i).",
    "Nothing in subparagraph (A) shall be construed to apply to any chemical which is removed from or ceases to be part of any smelting, refining, or other extraction process.",
    "Except in the case of any substance imported into the United States or exported from the United States, the term “xylene” does not include any separated isomer of xylene.",
    "No tax shall be imposed under section 4661(a) on any chromium, cobalt, or nickel which is diverted or recovered in the United States from any solid waste as part of a recycling process (and not as part of the original manufacturing or production process).",
    "Subparagraph (A) shall not apply during any period that required corrective action by the taxpayer at the unit at which the recycling occurs is uncompleted.",
    "For purposes of subparagraph (B), required corrective action shall be treated as uncompleted during the period—",
    "beginning on the date that the corrective action is required by the Administrator or an authorized State pursuant to—",
    "a final permit under section 3005 of the Solid Waste Disposal Act or a final order under section 3004 or 3008 of such Act, or",
    "a final order under section 106 of the Comprehensive Environmental Response, Compensation, and Liability Act of 1980, and",
    "ending on the date the Administrator or such State (as the case may be) certifies to the Secretary that such corrective action has been completed.",
    "In the case of corrective action requiring groundwater treatment, such action shall be treated as completed as of the close of the 10-year period beginning on the date such action is required if such treatment complies with the permit or order applicable under subparagraph (C)(i) throughout such period. The preceding sentence shall cease to apply beginning on the date such treatment ceases to comply with such permit or order.",
    "For purposes of this paragraph, the term “solid waste” has the meaning given such term by section 1004 of the Solid Waste Disposal Act, except that such term shall not include any byproduct, coproduct, or other waste from any process of smelting, refining, or otherwise extracting any metal.",
    "In the case of—",
    "nitric acid,",
    "sulfuric acid,",
    "ammonia, or",
    "methane used to produce ammonia,",
    "which is a qualified animal feed substance, no tax shall be imposed under section 4661(a).",
    "For purposes of this section, the term “qualified animal feed substance” means any substance—",
    "used in a qualified animal feed use by the manufacturer, producer, or importer,",
    "sold for use by any purchaser in a qualified animal feed use, or",
    "sold for resale by any purchaser for use, or resale for ultimate use, in a qualified animal feed use.",
    "The term “qualified animal feed use” means any use in the manufacture or production of animal feed or animal feed supplements, or of ingredients used in animal feed or animal feed supplements.",
    "For purposes of section 4661(a), if no tax was imposed by such section on the sale or use of any chemical by reason of subparagraph (A), the 1st person who sells or uses such chemical other than in a sale or use described in subparagraph (A) shall be treated as the manufacturer of such chemical.",
    "No tax shall be imposed under section 4661(a) on any organic taxable chemical while such chemical is part of an intermediate hydrocarbon stream containing one or more organic taxable chemicals.",
    "For purposes of this part, if any organic taxable chemical on which no tax was imposed by reason of subparagraph (A) is isolated, extracted, or otherwise removed from, or ceases to be part of, an intermediate hydrocarbon stream—",
    "such isolation, extraction, removal, or cessation shall be treated as use by the person causing such event, and",
    "such person shall be treated as the manufacturer of such chemical.",
    "Subparagraph (A) shall not apply to any sale of any intermediate hydrocarbon stream unless the registration requirements of clauses (i) and (ii) of subsection (c)(2)(B) are satisfied.",
    "For purposes of this paragraph, the term “organic taxable chemical” means any taxable chemical which is an organic substance.",
    "Except as provided in subsections (b) and (e), if any person manufactures, produces, or imports any taxable chemical and uses such chemical, then such person shall be liable for tax under section 4661 in the same manner as if such chemical were sold by such person.",
    "Except as provided in this paragraph, in any case in which a manufacturer, producer, or importer of a taxable chemical exchanges such chemical as part of an inventory exchange with another person—",
    "such exchange shall not be treated as a sale, and",
    "such other person shall, for purposes of section 4661, be treated as the manufacturer, producer, or importer of such chemical.",
    "Subparagraph (A) shall not apply to any inventory exchange unless—",
    "both parties are registered with the Secretary as manufacturers, producers, or importers of taxable chemicals, and",
    "the person receiving the taxable chemical has, at such time as the Secretary may prescribe, notified the manufacturer, producer, or importer of such person’s registration number and the internal revenue district in which such person is registered.",
    "For purposes of this paragraph, the term “inventory exchange” means any exchange in which 2 persons exchange property which is, in the hands of each person, property described in section 1221(a)(1).",
    "Under regulations prescribed by the Secretary, if—",
    "a tax under section 4661 was paid with respect to any taxable chemical, and",
    "such chemical was used by any person in the manufacture or production of any other substance which is a taxable chemical,",
    "then an amount equal to the tax so paid shall be allowed as a credit or refund (without interest) to such person in the same manner as if it were an overpayment of tax imposed by such section. In any case to which this paragraph applies, the amount of any such credit or refund shall not exceed the amount of tax imposed by such section on the other substance manufactured or produced (or which would have been imposed by such section on such other substance but for subsection (b) or (e) of this section).",
    "Under regulations prescribed by the Secretary, if—",
    "a tax under section 4661 was paid with respect to nitric acid, sulfuric acid, ammonia, or methane used to make ammonia without regard to subsection (b)(2), and",
    "any person uses such substance as a qualified fertilizer substance,",
    "then an amount equal to the excess of the tax so paid over the tax determined with regard to subsection (b)(2) shall be allowed as a credit or refund (without interest) to such person in the same manner as if it were an overpayment of tax imposed by this section.",
    "Under regulations prescribed by the Secretary, if—",
    "a tax under section 4661 was paid with respect to any chemical described in subparagraph (D) of subsection (b)(5) without regard to subsection (b)(5), and",
    "any person uses such chemical as a qualified fuel substance,",
    "then an amount equal to the excess of the tax so paid over the tax determined with regard to subsection (b)(5) shall be allowed as a credit or refund (without interest) to such person in the same manner as if it were an overpayment of tax imposed by this section.",
    "Under regulations prescribed by the Secretary, if—",
    "a tax under section 4661 was paid with respect to nitric acid, sulfuric acid, ammonia, or methane used to produce ammonia, without regard to subsection (b)(9), and",
    "any person uses such substance as a qualified animal feed substance,",
    "then an amount equal to the excess of the tax so paid over the tax determined with regard to subsection (b)(9) shall be allowed as a credit or refund (without interest) to such person in the same manner as if it were an overpayment of tax imposed by this section.",
    "No tax shall be imposed under section 4661 on the sale by the manufacturer or producer of any taxable chemical for export, or for resale by the purchaser to a second purchaser for export.",
    "Rules similar to the rules of section 4221(b) shall apply for purposes of subparagraph (A).",
    "Except as provided in subparagraph (B), if—",
    "tax under section 4661 was paid with respect to any taxable chemical, and",
    "such chemical was exported by any person, or",
    "such chemical was used as a material in the manufacture or production of a substance which was exported by any person and which, at the time of export, was a taxable substance (as defined in section 4672(a)),",
    "credit or refund (without interest) of such tax shall be allowed or made to the person who paid such tax.",
    "No credit or refund shall be allowed or made under subparagraph (A) unless the person who paid the tax establishes that he—",
    "has repaid or agreed to repay the amount of the tax to the person who exported the taxable chemical or taxable substance (as so defined), or",
    "has obtained the written consent of such exporter to the allowance of the credit or the making of the refund.",
    "The Secretary shall provide, in regulations, the circumstances under which a credit or refund (without interest) of the tax under section 4661 shall be allowed or made to the person who exported the taxable chemical or taxable substance, where—",
    "the person who paid the tax waives his claim to the amount of such credit or refund, and",
    "the person exporting the taxable chemical or taxable substance provides such information as the Secretary may require in such regulations.",
    "The Secretary shall prescribe such regulations as may be necessary to carry out the purposes of this subsection.",
    "The provisions of subsections (a)(3) and (b)(3) of section 7652 shall not apply to any tax imposed by section 4661."]
  -- US:4671
  | .substanceLevy =>
    ["There is hereby imposed a tax on any taxable substance sold or used by the importer thereof.",
    "Except as provided in paragraph (2), the amount of the tax imposed by subsection (a) with respect to any taxable substance shall be the amount of the tax which would have been imposed by section 4661 on the taxable chemicals used as materials in the manufacture or production of such substance if such taxable chemicals had been sold in the United States for use in the manufacture or production of such taxable substance.",
    "If the importer does not furnish to the Secretary (at such time and in such manner as the Secretary shall prescribe) sufficient information to determine under paragraph (1) the amount of the tax imposed by subsection (a) on any taxable substance, the amount of the tax imposed on such taxable substance shall be 10 percent of the appraised value of such substance as of the time such substance was entered into the United States for consumption, use, or warehousing.",
    "The Secretary may prescribe for each taxable substance a tax which, if prescribed, shall apply in lieu of the tax specified in paragraph (2) with respect to such substance. The tax prescribed by the Secretary shall be equal to the amount of tax which would be imposed by subsection (a) with respect to the taxable substance if such substance were produced using the predominant method of production of such substance.",
    "No tax shall be imposed by this section on the sale or use of any substance if tax is imposed on such sale or use under section 4611 or 4661.",
    "Rules similar to the following rules shall apply for purposes of applying this section with respect to taxable substances used or sold for use as described in such rules:",
    "Paragraphs (2), (5), and (9) of section 4662(b) (relating to tax-free sales of chemicals used as fuel or in the production of fertilizer or animal feed).",
    "Paragraphs (2), (3), and (4) of section 4662(d) (relating to refund or credit of tax on certain chemicals used as fuel or in the production of fertilizer or animal feed).",
    "No tax shall be imposed by this section after December 31, 2031 ."]
  -- US:4672
  | .listedSubstance =>
    ["For purposes of this subchapter—",
    "The term “taxable substance” means any substance which, at the time of sale or use by the importer, is listed as a taxable substance by the Secretary for purposes of this subchapter.",
    "A substance shall be listed under paragraph (1) if—",
    "the substance is contained in the list under paragraph (3), or",
    "the Secretary determines, in consultation with the Administrator of the Environmental Protection Agency and the Commissioner of U.S. Customs and Border Protection, that taxable chemicals constitute more than 20 percent of the weight (or more than 20 percent of the value) of the materials used to produce such substance (determined on the basis of the predominant method of production).",
    "If an importer or exporter of any substance requests that the Secretary determine whether such substance be listed as a taxable substance under paragraph (1) or be removed from such listing, the Secretary shall make such determination within 180 days after the date the request was filed.",
    "Cumene Methylene chloride Styrene Polypropylene Ammonium nitrate Propylene glycol Nickel oxide Formaldehyde Isopropyl alcohol Acetone Ethylene glycol Acrylonitrile Vinyl chloride Methanol Polyethylene resins, total Propylene oxide Polybutadiene Polypropylene resins Styrene-butadiene, latex Ethylene oxide Styrene-butadiene, snpf Ethylene dichloride Synthetic rubber, not containing fillers Cyclohexane Urea Isophthalic acid Ferronickel Maleic anhydride Ferrochromium nov 3 pct Phthalic anhydride Ferrochrome ov 3 pct. carbon Ethyl methyl ketone Unwrought nickel Chloroform Nickel waste and scrap Carbon tetrachloride Wrought nickel rods and wire Chromic acid Nickel powders Hydrogen peroxide Phenolic resins Polystyrene homo­polymer resins Polyvinylchloride resins Melamine Polystyrene resins and copolymers Acrylic and methacrylic acid resins Ethyl alcohol for nonbeverage use Vinyl resins Ethylbenzene Vinyl resins, NSPF.",
    "The Secretary shall add to the list under paragraph (3) substances which meet either the weight or value tests of paragraph (2)(B) and may remove from such list only substances which meet neither of such tests.",
    "For purposes of this subchapter—",
    "The term “importer” means the person entering the taxable substance for consumption, use, or warehousing.",
    "The terms “taxable chemical” and “United States” have the respective meanings given such terms by section 4662(a).",
    "The provisions of subsections (a)(3) and (b)(3) of section 7652 shall not apply to any tax imposed by section 4671."]
  -- US:4681
  | .ozoneSale =>
    ["There is hereby imposed a tax on—",
    "any ozone-depleting chemical sold or used by the manufacturer, producer, or importer thereof, and",
    "any imported taxable product sold or used by the importer thereof.",
    "The amount of the tax imposed by subsection (a) on each pound of ozone-depleting chemical shall be an amount equal to—",
    "the base tax amount, multiplied by",
    "the ozone-depletion factor for such chemical.",
    "The base tax amount for purposes of subparagraph (A) with respect to any sale or use during any calendar year after 1995 shall be $5.35 increased by 45 cents for each year after 1995.",
    "The amount of the tax imposed by subsection (a) on any imported taxable product shall be the amount of tax which would have been imposed by subsection (a) on the ozone-depleting chemicals used as materials in the manufacture or production of such product if such ozone-depleting chemicals had been sold in the United States on the date of the sale of such imported taxable product.",
    "Rules similar to the rules of paragraphs (2) and (3) of section 4671(b) shall apply."]
  -- US:4682
  | .ozoneRecovery =>
    ["For purposes of this subchapter—",
    "The term “ozone-depleting chemical” means any substance—",
    "which, at the time of the sale or use by the manufacturer, producer, or importer, is listed as an ozone-depleting chemical in the table contained in paragraph (2), and",
    "which is manufactured or produced in the United States or entered into the United States for consumption, use, or warehousing.",
    "Common name: Chemical nomenclature: CFC–11 trichlorofluoromethane CFC–12 dichlorodifluoromethane CFC–113 trichlorotrifluoroethane CFC–114 1,2-dichloro-1,1,2,2-tetra- fluoroethane CFC–115 chloropentafluoroethane Halon-1211 bromochlorodifluoro- methane Halon-1301 bromotrifluoromethane Halon-2402 dibromotetrafluoroethane Carbon tetrachloride Tetrachloromethane Methyl chloroform 1,1,1-trichloroethane CFC–13 CF3Cl CFC–111 C2FCl5 CFC–112 C2F2Cl4 CFC–211 C3FCl7 CFC–212 C3F2Cl6 CFC–213 C3F3Cl5 CFC–214 C3F4Cl4 CFC–215 C3F5Cl3 CFC–216 C3F6Cl2 CFC–217 C3F7Cl.",
    "For purposes of this subchapter, the term “ozone-depletion factor” means, with respect to an ozone-depleting chemical, the factor assigned to such chemical under the following table: Ozone-depleting chemical: Ozone-depletion factor: CFC–11 1.0 CFC–12 1.0 CFC–113 0.8 CFC–114 1.0 CFC–115 0.6 Halon-1211 3.0 Halon-1301 10.0 Halon-2402 6.0 Carbon tetrachloride 1.1 Methyl chloroform 0.1 CFC–13 1.0 CFC–111 1.0 CFC–112 1.0 CFC–211 1.0 CFC–212 1.0 CFC–213 1.0 CFC–214 1.0 CFC–215 1.0 CFC–216 1.0 CFC–217 1.0.",
    "For purposes of this subchapter—",
    "The term “imported taxable product” means any product (other than an ozone-depleting chemical) entered into the United States for consumption, use, or warehousing if any ozone-depleting chemical was used as material in the manufacture or production of such product.",
    "The term “imported taxable product” shall not include any product specified in regulations prescribed by the Secretary as using a de minimis amount of ozone-depleting chemicals as materials in the manufacture or production thereof. The preceding sentence shall not apply to any product in which any ozone-depleting chemical (other than methyl chloroform) is used for purposes of refrigeration or air conditioning, creating an aerosol or foam, or manufacturing electronic components.",
    "No tax shall be imposed by section 4681 on any ozone-depleting chemical which is diverted or recovered in the United States as part of a recycling process (and not as part of the original manufacturing or production process), or on any recycled Halon-1301 or recycled Halon-2402 imported from any country which is a signatory to the Montreal Protocol on Substances that Deplete the Ozone Layer.",
    "No tax shall be imposed by section 4681—",
    "on the use of any ozone-depleting chemical in the manufacture or production of any other chemical if the ozone-depleting chemical is entirely consumed in such use,",
    "on the sale by the manufacturer, producer, or importer of any ozone-depleting chemical—",
    "for a use by the purchaser which meets the requirements of clause (i), or",
    "for resale by the purchaser to a second purchaser for a use by the second purchaser which meets the requirements of clause (i).",
    "Clause (ii) shall apply only if the manufacturer, producer, and importer, and the 1st and 2d purchasers (if any), meet such registration requirements as may be prescribed by the Secretary.",
    "Under regulations prescribed by the Secretary, if—",
    "a tax under this subchapter was paid with respect to any ozone-depleting chemical, and",
    "such chemical was used (and entirely consumed) by any person in the manufacture or production of any other chemical,",
    "then an amount equal to the tax so paid shall be allowed as a credit or refund (without interest) to such person in the same manner as if it were an overpayment of tax imposed by section 4681.",
    "Except as provided in subparagraph (B), rules similar to the rules of section 4662(e) (other than section 4662(e)(2)(A)(ii)(II)) shall apply for purposes of this subchapter.",
    "The aggregate tax benefit allowable under subparagraph (A) with respect to ozone-depleting chemicals manufactured, produced, or imported by any person during a calendar year shall not exceed the sum of—",
    "the amount equal to the 1986 export percentage of the aggregate tax which would (but for this subsection and subsection (g)) be imposed by this subchapter with respect to the maximum quantity of ozone-depleting chemicals permitted to be manufactured or produced by such person during such calendar year under regulations prescribed by the Environmental Protection Agency (other than chemicals with respect to which subclause (II) applies),",
    "the aggregate tax which would (but for this subsection and subsection (g)) be imposed by this subchapter with respect to any additional production allowance granted to such person with respect to ozone-depleting chemicals manufactured or produced by such person during such calendar year by the Environmental Protection Agency under 40 CFR Part 82 (as in effect on September 14, 1989 ), and",
    "the aggregate tax which was imposed by this subchapter with respect to ozone-depleting chemicals imported by such person during the calendar year.",
    "A person’s 1986 export percentage is the percentage equal to the ozone-depletion factor adjusted pounds of ozone-depleting chemicals manufactured or produced by such person during 1986 which were exported during 1986, divided by the ozone-depletion factor adjusted pounds of all ozone-depleting chemicals manufactured or produced by such person during 1986. The percentage determined under the preceding sentence shall be computed by taking into account the sum of such person’s direct 1986 exports (as determined by the Environmental Protection Agency) and such person’s indirect 1986 exports (as allocated to such person by such Agency in determining such person’s consumption and production rights for ozone-depleting chemicals).",
    "Subparagraph (B) shall be applied separately with respect to newly listed chemicals and other chemicals.",
    "In applying subparagraph (B) to newly listed chemicals—",
    "subparagraph (B) shall be applied by substituting “1989” for “1986” each place it appears, and",
    "clause (i)(II) thereof shall be applied by substituting for the regulations referred to therein any regulations (whether or not prescribed by the Secretary) which the Secretary determines are comparable to the regulations referred to in such clause with respect to newly listed chemicals.",
    "For purposes of this subparagraph, the term “newly listed chemical” means any substance which appears in the table contained in subsection (a)(2) below Halon-2402.",
    "For purposes of this subchapter—",
    "The term “importer” means the person entering the article for consumption, use, or warehousing.",
    "The term “United States” has the meaning given such term by section 4612(a)(4).",
    "In the case of a fraction of a pound, the tax imposed by this subchapter shall be the same fraction of the amount of such tax imposed on a whole pound.",
    "The provisions of subsections (a)(3) and (b)(3) of section 7652 shall not apply to any tax imposed by this subchapter.",
    "No tax shall be imposed by section 4681 on—",
    "any use of any substance as a propellant in metered-dose inhalers, or",
    "any qualified sale by the manufacturer, producer, or importer of any substance.",
    "For purposes of subparagraph (A), the term “qualified sale” means any sale by the manufacturer, producer, or importer of any substance—",
    "for use by the purchaser as a propellant in metered dose inhalers, or",
    "for resale by the purchaser to a 2d purchaser for such use by the 2d purchaser.",
    "The preceding sentence shall apply only if the manufacturer, producer, and importer, and the 1st and 2d purchasers (if any) meet such registration requirements as may be prescribed by the Secretary.",
    "If any substance on which tax was paid under this subchapter is used by any person as a propellant in metered-dose inhalers, credit or refund without interest shall be allowed to such person in an amount equal to the tax so paid. Amounts payable under the preceding sentence with respect to uses during the taxable year shall be treated as described in section 34(a) for such year unless claim thereof has been timely filed under this paragraph.",
    "If, on any tax-increase date, any ozone-depleting chemical is held by any person (other than the manufacturer, producer, or importer thereof) for sale or for use in further manufacture, there is hereby imposed a floor stocks tax.",
    "The amount of the tax imposed by subparagraph (A) shall be the excess (if any) of—",
    "the tax which would be imposed under section 4681 on such substance if the sale of such chemical by the manufacturer, producer, or importer thereof had occurred on the tax-increase date, over",
    "the prior tax (if any) imposed by this subchapter on such substance.",
    "For purposes of this paragraph, the term “tax-increase date” means January 1 of any calendar year.",
    "The taxes imposed by this subsection on January 1 of any calendar year shall be paid on or before June 30 of such year.",
    "All other provisions of law, including penalties, applicable with respect to the taxes imposed by section 4681 shall apply to the floor stocks taxes imposed by this subsection."]
  -- US:5001
  | .spiritTax =>
    ["There is hereby imposed on all distilled spirits produced in or imported into the United States a tax at the rate of $13.50 on each proof gallon and a proportionate tax at the like rate on all fractional parts of a proof gallon.",
    "All products of distillation, by whatever name known, which contain distilled spirits, on which the tax imposed by law has not been paid, and any alcoholic ingredient added to such products, shall be considered and taxed as distilled spirits.",
    "Wines containing more than 24 percent of alcohol by volume shall be taxed as distilled spirits.",
    "Any person who removes, sells, transports, or uses distilled spirits, withdrawn free of tax under section 5214(a) or section 7510, in violation of laws or regulations now or hereafter in force pertaining thereto, and all such distilled spirits shall be subject to all provisions of law relating to distilled spirits subject to tax, including those requiring payment of the tax thereon; and the person so removing, selling, transporting, or using the distilled spirits shall be required to pay such tax.",
    "Any person who produces, withdraws, sells, transports, or uses denatured distilled spirits or articles in violation of laws or regulations now or hereafter in force pertaining thereto, and all such denatured distilled spirits or articles shall be subject to all provisions of law pertaining to distilled spirits that are not denatured, including those requiring the payment of tax thereon; and the person so producing, withdrawing, selling, transporting, or using the denatured distilled spirits or articles shall be required to pay such tax.",
    "If any volatile fruit-flavor concentrate (or any fruit mash or juice from which such concentrate is produced) containing one-half of 1 percent or more of alcohol by volume, which is manufactured free from tax under section 5511, is sold, transported, or used by any person in violation of the provisions of this chapter or regulations promulgated thereunder, such person and such concentrate, mash, or juice shall be subject to all provisions of this chapter pertaining to distilled spirits and wines, including those requiring the payment of tax thereon; and the person so selling, transporting, or using such concentrate, mash, or juice shall be required to pay such tax.",
    "Imported liqueurs and cordials, or similar compounds, containing distilled spirits, shall be taxed as distilled spirits.",
    "There is hereby imposed on all imported distilled spirits withdrawn from customs custody under section 5232 without payment of the internal revenue tax, and thereafter withdrawn from bonded premises for beverage purposes, an additional tax equal to the duty which would have been paid had such spirits been imported for beverage purposes, less the duty previously paid thereon.",
    "Except as provided in section 5314, upon bay rum, or any article containing distilled spirits, brought from Puerto Rico into the United States for consumption or sale there is hereby imposed a tax on the spirits contained therein at the rate imposed on distilled spirits produced in the United States.",
    "The tax shall attach to distilled spirits as soon as this substance is in existence as such, whether it be subsequently separated as pure or impure spirits, or be immediately, or at any subsequent time, transferred into any other substance, either in the process of original production or by any subsequent process.",
    "In the case of a distilled spirits operation, the otherwise applicable tax rate under subsection (a)(1) shall be—",
    "$2.70 per proof gallon on the first 100,000 proof gallons of distilled spirits, and",
    "$13.34 per proof gallon on the first 22,130,000 of 1 1 So in original. proof gallons of distilled spirits to which subparagraph (A) does not apply,",
    "which have been distilled or processed by such operation and removed during the calendar year for consumption or sale, or which have been imported by the importer into the United States during the calendar year but only if the importer is an electing importer under paragraph (3) and the proof gallons of distilled spirits have been assigned to the importer pursuant to such paragraph.",
    "In the case of a controlled group, the proof gallon quantities specified under subparagraphs (A) and (B) of paragraph (1) shall be applied to such group and apportioned among the members of such group in such manner as the Secretary or their delegate shall by regulations prescribe.",
    "For purposes of subparagraph (A), the term “controlled group” shall have the meaning given such term by subsection (a) of section 1563, except that “more than 50 percent” shall be substituted for “at least 80 percent” each place it appears in such subsection.",
    "Under regulations prescribed by the Secretary, principles similar to the principles of subparagraphs (A) and (B) shall be applied to a group under common control where one or more of the persons is not a corporation.",
    "Pursuant to rules issued by the Secretary, two or more entities (whether or not under common control) that produce or process distilled spirits under a license, franchise, or other arrangement shall be treated as a single taxpayer for purposes of the application of this subsection.",
    "In the case of any proof gallons of distilled spirits which have been produced outside of the United States and imported into the United States, the rate of tax applicable under paragraph (1) (referred to in this paragraph as the “reduced tax rate”) may be assigned by the distilled spirits operation (provided that such operation makes an election described in subparagraph (B)(ii)) to any electing importer of such proof gallons pursuant to the requirements established by the Secretary under subparagraph (B).",
    "The Secretary of the Treasury, after consultation with the Secretary of the Department of Homeland Security, shall, through such rules, regulations, and procedures as are determined appropriate, establish procedures for assignment of the reduced tax rate provided under this paragraph, which shall include—",
    "a limitation to ensure that the number of proof gallons of distilled spirits for which the reduced tax rate has been assigned by a distilled spirits operation—",
    "to any importer does not exceed the number of proof gallons produced by such operation during the calendar year which were imported into the United States by such importer, and",
    "to all importers does not exceed the 22,230,000 proof gallons of distilled spirits to which the reduced tax rate applies,",
    "procedures that allow the election of a distilled spirits operation to assign and an importer to receive the reduced tax rate provided under this paragraph,",
    "requirements that the distilled spirits operation provide any information as the Secretary determines necessary and appropriate for purposes of carrying out this paragraph, and",
    "procedures that allow for revocation of eligibility of the distilled spirits operation and the importer for the reduced tax rate provided under this paragraph in the case of any erroneous or fraudulent information provided under clause (iii) which the Secretary deems to be material to qualifying for such reduced rate.",
    "For purposes of this section, any importer making an election described in subparagraph (B)(ii) shall be deemed to be a member of the controlled group of the distilled spirits operation, as described under paragraph (2).",
    "For purposes of this paragraph, in the case of a controlled group, rules similar to section 5051(a)(5)(B) shall apply.",
    "In the case of any proof gallons of distilled spirits which have been produced outside the United States and imported into the United States, if such proof gallons of distilled spirits are removed after December 31, 2022 —",
    "paragraph (1) shall not apply, and",
    "the amount determined under subparagraph (B) shall be allowed as a refund, determined for periods not less frequently than quarterly, to the importer in the same manner as if such amount were an overpayment of tax imposed by this section.",
    "The amount determined under this subparagraph with respect to any importer for any period is an amount equal to the sum of—",
    "the excess (if any) of—",
    "the amount of tax imposed under this subpart on proof gallons of distilled spirits referred to in subparagraph (A) which were removed during such period, over",
    "the amount of tax which would have been imposed under this subpart on such proof gallons of distilled spirits if this section were applied without regard to this paragraph, plus",
    "the amount of interest which would be allowed and paid on an overpayment of tax at the overpayment rate established under section 6621(a)(1) (without regard to the second sentence thereof) were such rate applied to the excess (if any) determined under clause (i) for the number of days in the filing period for which the refund under this paragraph is being determined.",
    "Subparagraph (A)(ii) shall apply only if the importer is an electing importer under paragraph (3) and the proof gallons of distilled spirits have been assigned to the importer pursuant to such paragraph.",
    "For purposes of refunds allowed under this paragraph, section 6611(e) shall be applied by substituting “90 days” for “45 days” each place it appears.",
    "A distilled spirit shall not be treated as processed for purposes of this subsection unless a process described in section 5002(a)(5)(A) (other than bottling) is performed with respect to such distilled spirit.",
    "For provisions relating to the tax on shipments to the United States of taxable articles from Puerto Rico and the Virgin Islands, see section 7652."]
  -- US:5002
  | .spiritScope =>
    ["For purposes of this chapter—",
    "The term “distilled spirits plant” means an establishment which is qualified under subchapter B to perform any distilled spirits operation.",
    "The term “distilled spirits operation” means any operation for which qualification is required under subchapter B.",
    "The term “bonded premises”, when used with respect to distilled spirits, means the premises of a distilled spirits plant, or part thereof, on which distilled spirits operations are authorized to be conducted.",
    "The term “distiller” includes any person who—",
    "produces distilled spirits from any source or substance,",
    "brews or makes mash, wort, or wash fit for distillation or for the production of distilled spirits (other than the making or using of mash, wort, or wash in the authorized production of wine or beer, or the production of vinegar by fermentation),",
    "by any process separates alcoholic spirits from any fermented substance, or",
    "making or keeping mash, wort, or wash, has a still in his possession or use.",
    "The term “processor”, when used with respect to distilled spirits, means any person who—",
    "manufactures, mixes, or otherwise processes distilled spirits, or",
    "manufactures any article.",
    "The term “processor” includes (but is not limited to) a rectifier, bottler, and denaturer.",
    "In applying paragraph (5), there shall not be taken into account—",
    "Any process which is the operation of a distiller.",
    "Any mixing (after determination of tax) of distilled spirits for immediate consumption.",
    "Any process performed by an apothecary with respect to distilled spirits which such apothecary uses exclusively in the preparation or making up of medicines unfit for use for beverage purposes.",
    "The term “warehouseman”, when used with respect to distilled spirits, means any person who stores bulk distilled spirits.",
    "The terms “distilled spirits”, “alcoholic spirits”, and “spirits” mean that substance known as ethyl alcohol, ethanol, or spirits of wine in any form (including all dilutions and mixtures thereof from whatever source or by whatever process produced).",
    "The term “bulk distilled spirits” means distilled spirits in a container having a capacity in excess of 1 wine gallon.",
    "The term “proof spirits” means that liquid which contains one-half its volume of ethyl alcohol of a specific gravity of 0.7939 at 60 degrees Fahrenheit (referring to water at 60 degrees Fahrenheit as unity).",
    "The term “proof gallon” means a United States gallon of proof spirits, or the alcoholic equivalent thereof.",
    "The term “container”, when used with respect to distilled spirits, means any receptacle, vessel, or form of package, bottle, tank, or pipeline used, or capable of use, for holding, storing, transferring, or conveying distilled spirits.",
    "The term “approved container”, when used with respect to distilled spirits, means a container the use of which is authorized by regulations prescribed by the Secretary.",
    "Unless another meaning is distinctly expressed or manifestly intended, the term “article” means any substance in the manufacture of which denatured distilled spirits are used.",
    "The terms “export”, “exported”, and “exportation” include shipments to a possession of the United States.",
    "For definition of manufacturer of stills, see section 5102.",
    "For definition of dealer, see section 5121(c)(3).",
    "For definitions of wholesale dealers, see section 5121(c).",
    "For definitions of retail dealers, see section 5122(c).",
    "For definitions of general application to this title, see chapter 79."]
  -- US:5010
  | .ingredientRate =>
    ["On each proof gallon of the wine content of distilled spirits, there shall be allowed a credit against the tax imposed by section 5001 (or 7652) equal to the excess of—",
    "$13.50, over",
    "the rate of tax which would be imposed on the wine under section 5041(b) but for its removal to bonded premises.",
    "On each proof gallon of the flavors content of distilled spirits, there shall be allowed a credit against the tax imposed by section 5001 (or 7652) equal to $13.50.",
    "In the case of any fractional part of a proof gallon of the wine content, or of the flavors content, of distilled spirits, a proportionate credit shall be allowed.",
    "The credit allowable by subsection (a)—",
    "shall be determined at the same time the tax is determined under section 5006 (or 7652) on the distilled spirits containing the wine or flavors, and",
    "shall be allowable at the time the tax imposed by section 5001 (or 7652) on such distilled spirits is payable as if the credit allowable by this section constituted a reduction in the rate of tax.",
    "For purposes of this section, the wine content, and the flavors content, of imported distilled spirits shall be established by such chemical analysis, certification, or other methods as may be set forth in regulations prescribed by the Secretary.",
    "For purposes of this section—",
    "The term “wine content” means alcohol derived from wine.",
    "The term “wine”—",
    "means wine on which tax would be imposed by paragraph (1), (2), or (3) of section 5041(b) but for its removal to bonded premises, and",
    "does not include any substance which has been subject to distillation at a distilled spirits plant after receipt in bond.",
    "Except as provided in subparagraph (B), the term “flavors content” means alcohol derived from flavors of a type for which drawback is allowable under section 5114.",
    "The term “flavors content” does not include—",
    "alcohol derived from flavors made at a distilled spirits plant,",
    "alcohol derived from flavors distilled at a distilled spirits plant, and",
    "in the case of any distilled spirits product, alcohol derived from flavors to the extent such alcohol exceeds (on a proof gallon basis) 2½ percent of the finished product."]
  -- US:5041
  | .wineLevy =>
    ["There is hereby imposed on all wines (including imitation, substandard, or artificial wine, and compounds sold as wine) having not in excess of 24 percent of alcohol by volume, in bond in, produced in, or imported into, the United States, taxes at the rates shown in subsection (b), such taxes to be determined as of the time of removal for consumption or sale. All wines containing more than 24 percent of alcohol by volume shall be classed as distilled spirits and taxed accordingly. Subject to subsection (h), still wines shall include those wines containing not more than 0.392 gram of carbon dioxide per hundred milliliters of wine; except that the Secretary may by regulations prescribe such tolerances to this maximum limitation as may be reasonably necessary in good commercial practice.",
    "On still wines containing not more than 16 percent of alcohol by volume, $1.07 per wine gallon;",
    "On still wines containing more than 16 percent and not exceeding 21 percent of alcohol by volume, $1.57 per wine gallon;",
    "On still wines containing more than 21 percent and not exceeding 24 percent of alcohol by volume, $3.15 per wine gallon;",
    "On champagne and other sparkling wines, $3.40 per wine gallon;",
    "On artificially carbonated wines, $3.30 per wine gallon; and",
    "On hard cider, 22.6 cents per wine gallon.",
    "There shall be allowed as a credit against any tax imposed by this title (other than chapters 2, 21, and 22) an amount equal to the sum of—",
    "$1 per wine gallon on the first 30,000 wine gallons of wine, plus",
    "90 cents per wine gallon on the first 100,000 wine gallons of wine to which clause (i) does not apply, plus",
    "53.5 cents per wine gallon on the first 620,000 wine gallons of wine to which clauses (i) and (ii) do not apply,",
    "which are produced by the producer and removed during the calendar year for consumption or sale, or which are imported by the importer into the United States during the calendar year but only if the importer is an electing importer under paragraph (6) and the wine gallons of wine have been assigned to the importer pursuant to such paragraph.",
    "In the case of wine described in subsection (b)(6), subparagraph (A) of this paragraph shall be applied—",
    "in clause (i) of such subparagraph, by substituting “6.2 cents” for “$1”,",
    "in clause (ii) of such subparagraph, by substituting “5.6 cents” for “90 cents”, and",
    "in clause (iii) of such subparagraph, by substituting “3.3 cents” for “53.5 cents”.",
    "The credit allowable by paragraph (1)—",
    "shall be determined at the same time the tax is determined under subsection (a) of this section, and",
    "shall be allowable at the time any tax described in paragraph (1) is payable as if the credit allowable by this subsection constituted a reduction in the rate of such tax.",
    "Rules similar to rules of section 5051(a)(5) shall apply for purposes of this subsection.",
    "Any deduction under subtitle A with respect to any tax against which a credit is allowed under this subsection shall only be for the amount of such tax as reduced by such credit.",
    "If—",
    "wine produced by any person would be eligible for any credit under paragraph (1) if removed by such person during the calendar year,",
    "wine produced by such person is removed during such calendar year by any other person (hereafter in this paragraph referred to as the “transferee”) to whom such wine was transferred in bond and who is liable for the tax imposed by this section with respect to such wine, and",
    "such producer holds title to such wine at the time of its removal and provides to the transferee such information as is necessary to properly determine the transferee’s credit under this paragraph,",
    "then, the transferee (and not the producer) shall be allowed the credit under paragraph (1) which would be allowed to the producer if the wine removed by the transferee had been removed by the producer on that date.",
    "In the case of any wine gallons of wine which have been produced outside of the United States and imported into the United States, the credit allowable under paragraph (1) (referred to in this paragraph as the “tax credit”) may be assigned by the person who produced such wine (referred to in this paragraph as the “foreign producer”), provided that such person makes an election described in subparagraph (B)(ii), to any electing importer of such wine gallons pursuant to the requirements established by the Secretary under subparagraph (B).",
    "The Secretary of the Treasury, after consultation with the Secretary of the Department of Homeland Security, shall, through such rules, regulations, and procedures as are determined appropriate, establish procedures for assignment of the tax credit provided under this paragraph, which shall include—",
    "a limitation to ensure that the number of wine gallons of wine for which the tax credit has been assigned by a foreign producer—",
    "to any importer does not exceed the number of wine gallons of wine produced by such foreign producer during the calendar year which were imported into the United States by such importer, and",
    "to all importers does not exceed the 750,000 wine gallons of wine to which the tax credit applies,",
    "procedures that allow the election of a foreign producer to assign and an importer to receive the tax credit provided under this paragraph,",
    "requirements that the foreign producer provide any information as the Secretary determines necessary and appropriate for purposes of carrying out this paragraph, and",
    "procedures that allow for revocation of eligibility of the foreign producer and the importer for the tax credit provided under this paragraph in the case of any erroneous or fraudulent information provided under clause (iii) which the Secretary deems to be material to qualifying for such credit.",
    "For purposes of this section, any importer making an election described in subparagraph (B)(ii) shall be deemed to be a member of the controlled group of the foreign producer, as described under paragraph (3).",
    "In the case of any wine gallons of wine which have been produced outside the United States and imported into the United States, if such wine gallons are removed after December 31, 2022 —",
    "paragraph (1) shall not apply, and",
    "the amount determined under subparagraph (B) shall be allowed as a refund, determined for periods not less frequently than quarterly, to the importer in the same manner as if such amount were an overpayment of tax imposed by this section.",
    "The amount determined under this subparagraph with respect to any importer for any period is an amount equal to the sum of—",
    "excess (if any) of—",
    "the amount of tax imposed under this section on wine gallons of wine referred to in subparagraph (A) which were removed during such period, over",
    "the amount of tax which would have been imposed under this section (including any allowable credits) on such gallons of wine if this section were applied without regard to this paragraph, plus",
    "the amount of interest which would be allowed and paid on an overpayment of tax at the overpayment rate established under section 6621(a)(1) (without regard to the second sentence thereof) were such rate applied to the excess (if any) determined under clause (i) for the number of days in the filing period for which the refund under this paragraph is being determined.",
    "Subparagraph (A)(ii) shall apply only if the importer is an electing importer under paragraph (6) and the wine gallons of wine have been assigned to the importer pursuant to such paragraph.",
    "For purposes of refunds allowed under this paragraph, section 6611(e) shall be applied by substituting “90 days” for “45 days” each place it appears.",
    "The Secretary may prescribe such regulations as may be necessary to carry out the purposes of this subsection, including regulations to ensure proper calculation of the credit provided in this subsection.",
    "For the purpose of this chapter, the term “wine gallon” means a United States gallon of liquid measure equivalent to the volume of 231 cubic inches. On lesser quantities the tax shall be paid proportionately (fractions of less than one-tenth gallon being converted to the nearest one-tenth gallon, and five-hundredths gallon being converted to the next full one-tenth gallon).",
    "Where the Secretary finds that the revenue will not be endangered thereby, he may by regulation prescribe tolerances (but not greater than ½ of 1 percent) for bottles and other containers, and, if such tolerances are prescribed, no assessment shall be made and no tax shall be collected for any excess in any case where the contents of a bottle or other container are within the limit of the applicable tolerance prescribed.",
    "Notwithstanding subsection (a), any wine produced in the United States at any place other than the bonded premises provided for in this chapter shall (except as provided in section 5042 in the case of tax-free production) be subject to tax at the rate prescribed in subsection (b) at the time of production and whether or not removed for consumption or sale.",
    "For purposes of subsection (b)(6), the term “hard cider” means a wine—",
    "containing not more than 0.64 gram of carbon dioxide per hundred milliliters of wine, except that the Secretary may by regulations prescribe such tolerances to this limitation as may be reasonably necessary in good commercial practice,",
    "which is derived primarily—",
    "from apples or pears, or",
    "from—",
    "apple juice concentrate or pear juice concentrate, and",
    "water,",
    "which contains no fruit product or fruit flavoring other than apple or pear, and",
    "which contains at least one-half of 1 percent and less than 8.5 percent alcohol by volume.",
    "For purposes of subsections (a) and (b)(1), mead and low alcohol by volume wine shall be deemed to be still wines containing not more than 16 percent of alcohol by volume.",
    "For purposes of this section, the term “mead” means a wine—",
    "containing not more than 0.64 gram of carbon dioxide per hundred milliliters of wine, except that the Secretary may by regulations prescribe such tolerances to this limitation as may be reasonably necessary in good commercial practice,",
    "which is derived solely from honey and water,",
    "which contains no fruit product or fruit flavoring, and",
    "which contains less than 8.5 percent alcohol by volume.",
    "For purposes of this section, the term “low alcohol by volume wine” means a wine—",
    "containing not more than 0.64 gram of carbon dioxide per hundred milliliters of wine, except that the Secretary may by regulations prescribe such tolerances to this limitation as may be reasonably necessary in good commercial practice,",
    "which is derived—",
    "primarily from grapes, or",
    "from grape juice concentrate and water,",
    "which contains no fruit product or fruit flavoring other than grape, and",
    "which contains less than 8.5 percent alcohol by volume."]
  -- US:5051
  | .beerLevy =>
    ["A tax is hereby imposed on all beer brewed or produced, and removed for consumption or sale, within the United States, or imported into the United States. Except as provided in paragraph (2), the rate of such tax shall be—",
    "$16 on the first 6,000,000 barrels of beer—",
    "brewed by the brewer and removed during the calendar year for consumption or sale, or",
    "imported by the importer into the United States during the calendar year but only if the importer is an electing importer under paragraph (4) and the barrels have been assigned to the importer pursuant to such paragraph, and",
    "$18 on any barrels of beer to which clause (i) does not apply.",
    "For purposes of this section, a barrel shall contain not more than 31 gallons of beer, and any tax imposed under this section shall be applied at a like rate for any other quantity or for fractional parts of a barrel.",
    "In the case of a brewer who produces not more than 2,000,000 barrels of beer during the calendar year, the per barrel rate of the tax imposed by this section shall be $3.50 on the first 60,000 barrels of beer which are removed in such year for consumption or sale and which have been brewed or produced by such brewer at qualified breweries in the United States.",
    "The Secretary may prescribe such regulations as may be necessary to prevent the reduced rates provided in this paragraph from benefiting any person who produces more than 2,000,000 barrels of beer during a calendar year.",
    "Where the Secretary or his delegate finds that the revenue will not be endangered thereby, he may by regulations prescribe tolerances for barrels and fractional parts of barrels, and, if such tolerances are prescribed, no assessment shall be made and no tax shall be collected for any excess in any case where the contents of a barrel or a fractional part of a barrel are within the limit of the applicable tolerance prescribed.",
    "In the case of any barrels of beer which have been brewed or produced outside of the United States and imported into the United States, the rate of tax applicable under clause (i) of paragraph (1)(A) (referred to in this paragraph as the “reduced tax rate”) may be assigned by the brewer (provided that the brewer makes an election described in subparagraph (B)(ii)) to any electing importer of such barrels pursuant to the requirements established by the Secretary under subparagraph (B).",
    "The Secretary, after consultation with the Secretary of the Department of Homeland Security, shall, through such rules, regulations, and procedures as are determined appropriate, establish procedures for assignment of the reduced tax rate provided under this paragraph, which shall include—",
    "a limitation to ensure that the number of barrels of beer for which the reduced tax rate has been assigned by a brewer—",
    "to any importer does not exceed the number of barrels of beer brewed or produced by such brewer during the calendar year which were imported into the United States by such importer, and",
    "to all importers does not exceed the 6,000,000 barrels to which the reduced tax rate applies,",
    "procedures that allow the election of a brewer to assign and an importer to receive the reduced tax rate provided under this paragraph,",
    "requirements that the brewer provide any information as the Secretary determines necessary and appropriate for purposes of carrying out this paragraph, and",
    "procedures that allow for revocation of eligibility of the brewer and the importer for the reduced tax rate provided under this paragraph in the case of any erroneous or fraudulent information provided under clause (iii) which the Secretary deems to be material to qualifying for such reduced rate.",
    "For purposes of this section, any importer making an election described in subparagraph (B)(ii) shall be deemed to be a member of the controlled group of the brewer, as described under paragraph (5).",
    "Except as provided in subparagraph (B), in the case of a controlled group, the 6,000,000 barrel quantity specified in paragraph (1)(A)(i) and the 2,000,000 barrel quantity specified in paragraph (2)(A) shall be applied to the controlled group, and the 6,000,000 barrel quantity specified in paragraph (1)(A)(i) and the 60,000 barrel quantity specified in paragraph (2)(A) shall be apportioned among the brewers who are members of such group in such manner as the Secretary or their delegate shall by regulations prescribe. For purposes of the preceding sentence, the term “controlled group” has the meaning assigned to it by subsection (a) of section 1563, except that for such purposes the phrase “more than 50 percent” shall be substituted for the phrase “at least 80 percent” in each place it appears in such subsection. Under regulations prescribed by the Secretary, principles similar to the principles of the preceding two sentences shall be applied to a group of brewers under common control where one or more of the brewers is not a corporation.",
    "For purposes of paragraph (4), in the case of a controlled group, the 6,000,000 barrel quantity specified in paragraph (1)(A)(i) shall be applied to the controlled group and apportioned among the members of such group in such manner as the Secretary shall by regulations prescribe. For purposes of the preceding sentence, the term “controlled group” has the meaning given such term under subparagraph (A). Under regulations prescribed by the Secretary, principles similar to the principles of the preceding two sentences shall be applied to a group of brewers under common control where one or more of the brewers is not a corporation.",
    "Pursuant to rules issued by the Secretary, two or more entities (whether or not under common control) that produce beer under a license, franchise, or other arrangement shall be treated as a single taxpayer for purposes of the application of this subsection.",
    "In the case of any barrels of beer which have been produced outside the United States and imported into the United States, if such barrels of beer are removed after December 31, 2022 —",
    "paragraph (1)(A)(i) shall not apply, and",
    "the amount determined under subparagraph (B) shall be allowed as a refund, determined for periods not less frequently than quarterly, to the importer in the same manner as if such amount were an overpayment of tax imposed by this section.",
    "The amount determined under this subparagraph with respect to any importer for any period is an amount equal to the sum of—",
    "excess (if any) of—",
    "the amount of tax imposed under this section on barrels of beer referred to in subparagraph (A) which were removed during such period, over",
    "the amount of tax which would have been imposed under this section on such barrels of beer if this section were applied without regard to this paragraph, plus",
    "the amount of interest which would be allowed and paid on an overpayment of tax at the overpayment rate established under section 6621(a)(1) (without regard to the second sentence thereof) were such rate applied to the excess (if any) determined under clause (i) for the number of days in the filing period for which the refund under this paragraph is being determined.",
    "Subparagraph (A)(ii) shall apply only if the importer is an electing importer under paragraph (4) and the barrels of beer have been assigned to the importer pursuant to such paragraph.",
    "For purposes of refunds allowed under this paragraph, section 6611(e) shall be applied by substituting “90 days” for “45 days” each place it appears.",
    "Nothing contained in this subpart or subchapter G shall be construed to authorize an assessment on the quantity of materials used in producing or purchased for the purpose of producing beer, nor shall the quantity of materials so used or purchased be evidence, for the purpose of taxation, of the quantity of beer produced; but the tax on all beer shall be paid as provided in section 5054, and not otherwise; except that this subsection shall not apply to cases of fraud, and nothing in this subsection shall have the effect to change the rules of law respecting evidence in any prosecution or suit.",
    "The production of any beer at any place in the United States shall be subject to tax at the rate prescribed in subsection (a) and such tax shall be due and payable as provided in section 5054(a)(3) unless—",
    "such beer is produced in a brewery qualified under the provisions of subchapter G, or",
    "such production is exempt from tax under section 5053(e) (relating to beer for personal or family use)."]
  -- US:5052
  | .beerScope =>
    ["For purposes of this chapter (except when used with reference to distilling or distilling material) the term beer means beer, ale, porter, stout, and other similar fermented beverages (including sake or similar products) of any name or description containing one-half of 1 percent or more of alcohol by volume, brewed or produced from malt, wholly or in part, or from any substitute therefor.",
    "For purposes of this subpart, the term gallon means the liquid measure containing 231 cubic inches.",
    "Except as provided for in the case of removal of beer without payment of tax, the term “removed for consumption or sale”, for the purposes of this subpart means—",
    "The sale and transfer of possession of beer for consumption at the brewery; or",
    "Any removal of beer from the brewery.",
    "For purposes of this chapter, the term “brewer” means any person who brews beer or produces beer for sale. Such term shall not include any person who produces only beer exempt from tax under section 5053(e)."]
  -- US:5067
  | .rateDenial =>
    ["In the case of beer, wine, or distilled spirits that are smuggled into the United States or produced other than as authorized by this chapter—",
    "the rates of tax under paragraphs (1)(A)(i) and (2) of section 5051(a) shall not apply in the case of any such beer,",
    "the credit under section 5041(c) shall not apply in the case of any such wine, and",
    "the rates of tax under section 5001(c) shall not apply in the case of any such distilled spirits."]
  -- US:5003
  | .removalPurpose =>
    ["For provisions authorizing the withdrawal of distilled spirits free of tax for use by Federal or State agencies, see sections 5214(a)(2) and 5313.",
    "For provisions authorizing the withdrawal of distilled spirits free of tax by nonprofit educational organizations, scientific universities or colleges of learning, laboratories, hospitals, blood banks, sanitariums, and charitable clinics, see section 5214(a)(3).",
    "For provisions authorizing the withdrawal of certain imported distilled spirits from customs custody without payment of tax, see section 5232.",
    "For provisions authorizing the withdrawal of denatured distilled spirits free of tax, see section 5214(a)(1).",
    "For provisions exempting from tax distilled spirits for use in production of vinegar by the vaporizing process, see section 5505(j).",
    "For provisions relating to the withdrawal of wine spirits without payment of tax for use in the production of wine, see section 5373.",
    "For provisions exempting from tax volatile fruit-flavor concentrates, see section 5511.",
    "For provisions authorizing the withdrawal of distilled spirits from bonded premises without payment of tax for export, see section 5214(a)(4).",
    "For provisions authorizing withdrawal of distilled spirits without payment of tax to customs bonded warehouses for export, see section 5214(a)(9).",
    "For provisions relating to withdrawal of distilled spirits without payment of tax as supplies for certain vessels and aircraft, see 19 U.S.C. 1309 .",
    "For provisions authorizing regulations for withdrawal of distilled spirits for use of United States free of tax, see section 7510.",
    "For provisions relating to withdrawal of distilled spirits without payment of tax to foreign-trade zones, see 19 U.S.C. 81c .",
    "For provisions relating to exemption from tax of taxable articles going into the possessions of the United States, see section 7653(b).",
    "For provisions authorizing the withdrawal of distilled spirits without payment of tax for use in certain research, development, or testing, see section 5214(a)(10).",
    "For provisions authorizing the withdrawal of distilled spirits without payment of tax for transfer to manufacturing bonded warehouses for manufacturing for export, see section 5214(a)(6).",
    "For provisions authorizing the withdrawal of articles from the bonded premises of a distilled spirits plant free of tax when contained in an article, see section 5214(a)(11).",
    "For provisions relating to allowance for certain losses in bond, see section 5008(a)."]
  -- US:5004
  | .spiritLien =>
    ["The tax imposed by section 5001(a)(1) shall be a first lien on the distilled spirits from the time the spirits are in existence as such until the tax is paid.",
    "The lien imposed by paragraph (1), or any similar lien imposed on the spirits under prior provisions of internal revenue law, shall terminate in the case of distilled spirits produced on premises qualified under internal revenue law for the production of distilled spirits when such distilled spirits are—",
    "withdrawn from bonded premises on determination of tax; or",
    "withdrawn from bonded premises free of tax under provisions of section 5214(a)(1), (2), (3), (11), or (12), or section 7510; or",
    "exported, deposited in a foreign-trade zone, used in the production of wine, laden as supplies upon, or used in the maintenance or repair of, certain vessels or aircraft, deposited in a customs bonded warehouse, or used in certain research, development, or testing, as provided by law.",
    "For provisions relating to extinguishing of lien in case of redistillation, see section 5223(e)."]
  -- US:5005
  | .distillerPerson =>
    ["The distiller or importer of distilled spirits shall be liable for the taxes imposed thereon by section 5001(a)(1).",
    "Every proprietor or possessor of, and every person in any manner interested in the use of, any still, distilling apparatus, or distillery, shall be jointly and severally liable for the taxes imposed by law on the distilled spirits produced therefrom.",
    "A person owning or having the right of control of not more than 10 percent of any class of stock of a corporate proprietor of a distilled spirits plant shall not be deemed to be a person liable for the tax for which such proprietor is liable under the provisions of paragraph (1). This exception shall not apply to an officer or director of such corporate proprietor.",
    "Every person operating bonded premises of a distilled spirits plant shall be liable for the internal revenue tax on all distilled spirits while the distilled spirits are stored on such premises, and on all distilled spirits which are in transit to such premises (from the time of removal from the transferor’s bonded premises) pursuant to application made by him. Such liability for the tax on distilled spirits shall continue until the distilled spirits are transferred or withdrawn from bonded premises as authorized by law, or until such liability for tax is relieved by reason of the provisions of section 5008(a). Nothing in this paragraph shall relieve any person from any liability imposed by subsection (a) or (b).",
    "When distilled spirits are transferred in bond in accordance with the provisions of section 5212, persons liable for the tax on such spirits under subsection (a) or (b), or under any similar prior provisions of internal revenue law, shall be relieved of such liability, if proprietors of transferring and receiving premises are independent of each other and neither has a proprietary interest, directly or indirectly, in the business of the other, and all persons liable for the tax under subsection (a) or (b), or under any similar prior provisions of internal revenue law, have divested themselves of all interest in the spirits so transferred. Such relief from liability shall be effective from the time of removal from the transferor’s bonded premises, or from the time of divestment of interest, whichever is later.",
    "All persons liable for the tax under subsection (a) or (b), or under any similar prior provisions of internal revenue law, shall be relieved of such liability as to distilled spirits withdrawn free of tax under the provisions of section 5214(a)(1), (2), (3), (11), or (12), or under section 7510, at the time such spirits are so withdrawn from bonded premises.",
    "Any person who withdraws distilled spirits from the bonded premises of a distilled spirits plant without payment of tax, as provided in section 5214(a)(4), (5), (6), (7), (8), (9), (10), or (13), shall be liable for the internal revenue tax on such distilled spirits, from the time of such withdrawal; and all persons liable for the tax on such distilled spirits under subsection (a) or (b), or under any similar prior provisions of internal revenue law, shall, at the time of such withdrawal, be relieved of any such liability on the distilled spirits so withdrawn if the person withdrawing such spirits and the person, or persons, liable for the tax under subsection (a) or (b), or under any similar prior provisions of internal revenue law, are independent of each other and neither has a proprietary interest, directly or indirectly, in the business of the other, and all persons liable for the tax under subsection (a) or (b), or under any similar prior provisions of internal revenue law, have divested themselves of all interest in the spirits so withdrawn.",
    "All persons liable for the tax on distilled spirits under paragraph (1) of this subsection, or under subsection (a) or (b), or under any similar prior provisions of internal revenue law, shall be relieved of any such liability at the time, as the case may be, the distilled spirits are exported, deposited in a foreign-trade zone, used in the production of wine, used in the production of nonbeverage wine or wine products, deposited in customs bonded warehouses, laden as supplies upon, or used in the maintenance or repair of, certain vessels or aircraft, or used in certain research, development, or testing, as provided by law.",
    "For provisions requiring bond covering operations at, and withdrawals from, distilled spirits plants, see section 5173.",
    "For provisions relating to transfer of tax liability to redistiller in case of redistillation, see section 5223.",
    "For liability for tax on denatured distilled spirits, articles, and volatile fruit-flavor concentrates, see section 5001(a)(5) and (6).",
    "For liability for tax on distilled spirits withdrawn free of tax, see section 5001(a)(4).",
    "For liability of wine producer for unlawfully using wine spirits withdrawn for the production of wine, see section 5391.",
    "For provisions relating to transfer of tax liability for wine, see section 5043(a)(1)(A)."]
  -- US:5006
  | .removalAssessment =>
    ["Except as otherwise provided in this section, the tax on distilled spirits shall be determined when the spirits are withdrawn from bond. Such tax shall be determined by such means as the Secretary shall by regulations prescribe, and with the use of such devices and apparatus (including but not limited to tanks and pipelines) as the Secretary may require. The tax on distilled spirits withdrawn from the bonded premises of a distilled spirits plant shall be determined upon completion of the gauge for determination of tax and before withdrawal from bonded premises, under such regulations as the Secretary shall prescribe.",
    "If the Secretary finds that the distiller has not accounted for all the distilled spirits produced by him, he shall, from all the evidence he can obtain, determine what quantity of distilled spirits was actually produced by such distiller, and an assessment shall be made for the difference between the quantity reported and the quantity shown to have been actually produced at the rate of tax imposed by law for every proof gallon.",
    "Where there is evidence satisfactory to the Secretary that there has been any loss of distilled spirits from any cask or other package deposited on bonded premises, other than a loss which by reason of section 5008(a) is not taxable, the Secretary may require the withdrawal from bonded premises of such distilled spirits, and direct the officer designated by him to collect the tax accrued on the original quantity of distilled spirits entered for deposit on bonded premises in such cask or package; except that, under regulations prescribed by the Secretary, when the extent of any loss from causes other than theft or unauthorized voluntary destruction can be established by the proprietor to the satisfaction of the Secretary an allowance of the tax on the loss so established may be credited against the tax on the original quantity. If such tax is not paid on demand it shall be assessed and collected as other taxes are assessed and collected.",
    "Where there is evidence satisfactory to the Secretary that there has been access, other than is authorized by law, to the contents of casks or packages stored on bonded premises, and the extent of such access is such as to evidence a lack of due diligence or a failure to employ necessary and effective controls on the part of the proprietor, the Secretary (in lieu of requiring the casks or packages to which such access has been had to be withdrawn and tax paid on the original quantity of distilled spirits entered for deposit on bonded premises in such casks or packages as provided in paragraph (1)) may assess an amount equal to the tax on 5 proof gallons of distilled spirits at the prevailing rate on each of the total number of such casks or packages as determined by him.",
    "The provisions of this subsection shall apply to distilled spirits which are filled into casks or packages, as authorized by law, after entry and deposit on bonded premises, whether by recasking, filling from storage tanks, consolidation of packages, or otherwise; and the quantity filled into such casks or packages shall be deemed to be the original quantity for the purpose of this subsection, in the case of loss from such casks or packages.",
    "The tax on any distilled spirits, removed from the place where they were distilled and (except as otherwise provided by law) not deposited in storage on bonded premises of a distilled spirits plant, shall, at any time within the period of limitation provided in section 6501, when knowledge of such fact is obtained by the Secretary, be assessed on the distiller of such distilled spirits (or other person liable for the tax) and payment of such tax immediately demanded and, on the neglect or refusal of payment, the Secretary shall proceed to collect the same by distraint. This paragraph shall not exclude any other remedy or proceeding provided by law.",
    "Except as otherwise provided by law, the tax on any distilled spirits produced in the United States at any place other than a qualified distilled spirits plant shall be due and payable immediately upon production.",
    "Distilled spirits smuggled or brought into the United States unlawfully shall, for purposes of this chapter, be held to be imported into the United States, and the internal revenue tax shall be due and payable at the time of such importation.",
    "For provisions relating to removal of distilled spirits from bonded premises on determination of tax, see section 5213."]
  -- US:5008
  | .spiritShortage =>
    ["No tax shall be collected in respect of distilled spirits lost or destroyed while in bond, except that such tax shall be collected—",
    "In the case of loss by theft, unless the Secretary finds that the theft occurred without connivance, collusion, fraud, or negligence on the part of the proprietor of the distilled spirits plant, owner, consignor, consignee, bailee, or carrier, or the employees or agents of any of them;",
    "In the case of voluntary destruction, unless such destruction is carried out as provided in subsection (b); and",
    "In the case of an unexplained shortage of bottled distilled spirits.",
    "In any case in which distilled spirits are lost or destroyed, whether by theft or otherwise, the Secretary may require the proprietor of the distilled spirits plant or other person liable for the tax to file a claim for relief from the tax and submit proof as to the cause of such loss. In every case where it appears that the loss was by theft, the burden shall be upon the proprietor of the distilled spirits plant or other person responsible for the distilled spirits tax to establish to the satisfaction of the Secretary that such loss did not occur as the result of connivance, collusion, fraud, or negligence on the part of the proprietor of the distilled spirits plant, owner, consignor, consignee, bailee, or carrier, or the employees or agents of any of them.",
    "In any case where the tax would not be collectible by virtue of paragraph (1), but such tax has been paid, the Secretary shall refund such tax.",
    "Except as provided in paragraph (5), no tax shall be abated, remitted, credited, or refunded under this subsection where the loss occurred after the tax was determined (as provided in section 5006(a)). The abatement, remission, credit, or refund of taxes provided for by paragraphs (1) and (3) in the case of loss of distilled spirits by theft shall only be allowed to the extent that the claimant is not indemnified against or recompensed in respect of the tax for such loss.",
    "The provisions of this subsection shall extend to and apply in respect of distilled spirits lost after the tax was determined and before completion of the physical removal of the distilled spirits from the bonded premises.",
    "The proprietor of the distilled spirits plant or other persons liable for the tax imposed by this chapter or by section 7652 with respect to any distilled spirits in bond may voluntarily destroy such spirits, but only if such destruction is under such supervision and under such regulations as the Secretary may prescribe.",
    "Whenever any distilled spirits on which tax has been determined or paid are returned to the bonded premises of a distilled spirits plant under section 5215(a), the Secretary shall abate or (without interest) credit or refund the tax imposed under section 5001(a)(1) (or the tax equal to such tax imposed under section 7652) on the spirits so returned.",
    "No allowance under paragraph (1) may be made unless claim therefor is filed within 6 months of the date of the return of the spirits. Such claim may be filed only by the proprietor of the distilled spirits plant to which the spirits were returned, and shall be filed in such form as the Secretary may by regulations prescribe.",
    "The provisions of subsection (a) shall be applicable to loss of distilled spirits occurring during transportation from bonded premises of a distilled spirits plant to—",
    "the port of export, in case of withdrawal under section 5214(a)(4);",
    "the customs manufacturing bonded warehouse, in case of withdrawal under section 5214(a)(6);",
    "the vessel or aircraft, in case of withdrawal under section 5214(a)(7);",
    "the foreign-trade zone, in case of withdrawal under section 5214(a)(8); and",
    "the customs bonded warehouse in the case of withdrawal under sections 5066 and 5214(a)(9).",
    "The provisions of subsection (a) shall be applicable to loss of distilled spirits withdrawn from bonded premises without payment of tax under section 5214(a)(10) for certain research, development, or testing, until such distilled spirits are used as provided by law.",
    "All provisions of law, including penalties, applicable in respect of the internal revenue tax on distilled spirits, shall, insofar as applicable and not inconsistent with subsection (c), be applicable to the credits or refunds provided for under such subsection to the same extent as if such credits or refunds constituted credits or refunds of such tax.",
    "For provisions relating to allowance for loss in case of wine spirits withdrawn for use in wine production, see section 5373(b)(3)."]
  -- US:5214
  | .withdrawalClass =>
    ["Distilled spirits on which the internal revenue tax has not been paid or determined may, subject to such regulations as the Secretary shall prescribe, be withdrawn from the bonded premises of any distilled spirits plant in approved containers—",
    "free of tax after denaturation of such spirits in the manner prescribed by law for—",
    "exportation;",
    "use in the manufacture of ether, chloroform, or other definite chemical substance where such distilled spirits are changed into some other chemical substance and do not appear in the finished product; or",
    "any other use in the arts and industries (except for uses prohibited by section 5273(b) or (d)) and for fuel, light, and power; or",
    "free of tax by, and for the use of, the United States or any governmental agency thereof, any State, any political subdivision of a State, or the District of Columbia, for nonbeverage purposes; or",
    "free of tax for nonbeverage purposes and not for resale or use in the manufacture of any product for sale—",
    "for the use of any educational organization described in section 170(b)(1)(A)(ii) which is exempt from income tax under section 501(a), or for the use of any scientific university or college of learning;",
    "for any laboratory for use exclusively in scientific research;",
    "for use at any hospital, blood bank, or sanitarium), (including use in making any analysis or test at such hospital, blood bank, or sanitarium), or at any pathological laboratory exclusively engaged in making analyses, or tests, for hospitals or sanitariums; or",
    "for the use of any clinic operated for charity and not for profit (including use in the compounding of bona fide medicines for treatment outside of such clinics of patients thereof); or",
    "without payment of tax for exportation, after making such application and entries, filing such bonds as are required by section 5175, and complying with such other requirements as may by regulations be prescribed; or",
    "without payment of tax for use in wine production, as authorized by section 5373; or",
    "without payment of tax for transfer to manufacturing bonded warehouses for manufacturing in such warehouses for export, as authorized by law; or",
    "without payment of tax for use of certain vessels and aircraft, as authorized by law; or",
    "without payment of tax for transfer to foreign-trade zones, as authorized by law; or",
    "without payment of tax, for transfer (for the purpose of storage pending exportation) to any customs bonded warehouse from which distilled spirits may be exported, and distilled spirits transferred to a customs bonded warehouse under this paragraph shall be entered, stored, and accounted for under such regulations and bonds as the Secretary may prescribe; or",
    "without payment of tax by a proprietor of bonded premises for use in research, development, or testing (other than consumer testing or other market analysis) of processes, systems, materials, or equipment, relating to distilled spirits or distilled spirits operations, under such limitations and conditions as to quantities, use, and accountability as the Secretary may by regulations require for the protection of the revenue; or",
    "free of tax when contained in an article (within the meaning of section 5002(a)(14)); or",
    "free of tax in the case of distilled spirits produced under section 5181; or",
    "without payment of tax for use on bonded wine cellar premises in the production of wine or wine products which will be rendered unfit for beverage use and removed pursuant to section 5362(d); or",
    "with respect to distilled spirits removed after December 31, 2019 , and before January 1, 2021 , free of tax for use in or contained in hand sanitizer produced and distributed in a manner consistent with any guidance issued by the Food and Drug Administration that is related to the outbreak of virus SARS–CoV–2 or coronavirus disease 2019 (COVID–19).",
    "For provisions relating to denaturation, see sections 5241 and 5242.",
    "For provisions requiring permit for users of distilled spirits withdrawn free of tax and for users of specially denatured distilled spirits, see section 5271.",
    "For provisions relating to withdrawal of distilled spirits without payment of tax for use of certain vessels and aircraft, as authorized by law, see 19 U.S.C. 1309 .",
    "For provisions relating to withdrawal of distilled spirits without payment of tax for manufacture in manufacturing bonded warehouse, see 19 U.S.C. 1311 .",
    "For provisions relating to foreign-trade zones, see 19 U.S.C. 81c .",
    "For provisions authorizing regulations for withdrawal of distilled spirits free of tax for use of the United States, see section 7510.",
    "For provisions authorizing removal of distillates to bonded wine cellars for use in the production of distilling material, see section 5373(c).",
    "For provisions relating to distilled spirits for use of foreign embassies, legations, etc., see section 5066."]
  -- US:5215
  | .bondedReturn =>
    ["Under such regulations as the Secretary may prescribe, distilled spirits on which tax has been determined or paid may be returned to the bonded premises of a distilled spirits plant but only for destruction, denaturation, redistillation, reconditioning, or rebottling.",
    "All provisions of this chapter applicable to distilled spirits in bond shall be applicable to distilled spirits returned to bonded premises under the provisions of this section on such return.",
    "Under such regulations as the Secretary shall prescribe, bottled distilled spirits withdrawn from bonded premises may be returned to bonded premises for relabeling or reclosing, and the tax under section 5001 shall not again be collected on such spirits.",
    "For provisions relating to the abatement, credit, or refund of tax on distilled spirits returned to a distilled spirits plant under this section, see section 5008(c)."]
  -- US:5223
  | .subsequentGauge =>
    ["The proprietor of a distilled spirits plant authorized to produce distilled spirits may, under such regulations as the Secretary shall prescribe, redistill any distilled spirits which have not been withdrawn from bonded premises.",
    "Distilled spirits which have been lawfully removed from bonded premises free of tax or without payment of tax may, under such regulations as the Secretary may prescribe, be returned for redistillation to the bonded premises of a distilled spirits plant authorized to produce distilled spirits.",
    "Articles, containing denatured distilled spirits, which were manufactured under the provisions of subchapter D or on the bonded premises of a distilled spirits plant, and the spirits residues of manufacturing processes related thereto, may be received, and the distilled spirits therein recovered by redistillation, on the bonded premises of a distilled spirits plant authorized to produce distilled spirits, under such regulations as the Secretary may prescribe.",
    "Distilled spirits recovered by the redistillation of denatured distilled spirits, or by the redistillation of the articles or residues described in subsection (c), may not be withdrawn from bonded premises except for industrial use or after denaturation thereof in the manner prescribed by law.",
    "All distilled spirits redistilled on bonded premises subsequent to production gauge shall be treated the same as if such spirits had been originally produced by the redistiller and all provisions of this chapter applicable to the original production of distilled spirits shall be applicable thereto. Any prior obligation as to taxes, liens, and bonds with respect to such distilled spirits shall be extinguished on redistillation. Nothing in this subsection shall be construed as affecting any provision of law relating to the labeling of distilled spirits or as limiting the authority of the Secretary to regulate the marking, branding, or identification of distilled spirits redistilled under this section."]
  -- US:5232
  | .bulkSpiritImport =>
    ["Distilled spirits imported or brought into the United States in bulk containers may, under such regulations as the Secretary shall prescribe, be withdrawn from customs custody and transferred in such bulk containers or by pipeline to the bonded premises of a distilled spirits plant without payment of the internal revenue tax imposed on such distilled spirits. The person operating the bonded premises of the distilled spirits plant to which such spirits are transferred shall become liable for the tax on distilled spirits withdrawn from customs custody under this section upon release of the spirits from customs custody, and the importer, or the person bringing such distilled spirits into the United States, shall thereupon be relieved of his liability for such tax.",
    "Distilled spirits transferred pursuant to subsection (a)—",
    "may be redistilled or denatured only if of 185 degrees or more of proof, and",
    "may be withdrawn for any purpose authorized by this chapter, in the same manner as domestic distilled spirits."]
  -- US:5007
  | .alcoholMethod =>
    ["The tax on domestic distilled spirits and on distilled spirits removed from customs custody under section 5232 shall be paid in accordance with section 5061.",
    "The internal revenue tax imposed by section 5001(a)(1) and (2) upon imported distilled spirits shall be collected by the Secretary and deposited as internal revenue collections, under such regulations as the Secretary may prescribe. Section 5688 shall be applicable to the disposition of imported spirits.",
    "For authority of the Secretary to make determinations and assessments of internal revenue taxes and penalties, see section 6201(a).",
    "For authority to assess tax on distilled spirits not bonded, see section 5006(c).",
    "For provisions relating to payment of tax, under certain conditions, on distilled spirits withdrawn free of tax, denatured distilled spirits, articles, and volatile fruit-flavor concentrates, see section 5001(a)(4), (5), and (6)."]
  -- US:5061
  | .periodicAlcoholTax =>
    ["The taxes on distilled spirits, wines, and beer shall be collected on the basis of a return. The Secretary shall, by regulation, prescribe the period or event for which such return shall be filed, the time for filing such return, the information to be shown in such return, and the time for payment of such tax.",
    "Notwithstanding the provisions of subsection (a), any taxes imposed on, or amounts to be paid or collected in respect of, distilled spirits, wines, and beer under—",
    "section 5001(a)(4), (5), or (6),",
    "section 5006(c) or (d),",
    "section 5041(f),",
    "section 5043(a)(3),",
    "section 5054(a)(3) or (4), or",
    "section 5505(a),",
    "shall be immediately due and payable at the time provided by such provisions (or if no specific time for payment is provided, at the time the event referred to in such provision occurs). Such taxes and amounts shall be assessed and collected by the Secretary on the basis of the information available to him in the same manner as taxes payable by return but with respect to which no return has been filed.",
    "The internal revenue taxes imposed by this part shall be in addition to any import duties unless such duties are specifically designated as being in lieu of internal revenue tax.",
    "Except as otherwise provided in this subsection, in the case of distilled spirits, wines, and beer to which this part applies (other than subsection (b) of this section) which are withdrawn under bond for deferred payment of tax, the last day for payment of such tax shall be the 14th day after the last day of the semimonthly period during which the withdrawal occurs.",
    "In the case of distilled spirits, wines, and beer which are imported into the United States (other than in bulk containers)—",
    "The last day for payment of tax shall be the 14th day after the last day of the semimonthly period during which the article is entered into the customs territory of the United States.",
    "Except as provided in subparagraph (D), in the case of an entry for warehousing, the last day for payment of tax shall not be later than the 14th day after the last day of the semimonthly period during which the article is removed from the 1st such warehouse.",
    "Except as provided in subparagraph (D) and in regulations prescribed by the Secretary, articles brought into a foreign trade zone shall, notwithstanding any other provision of law, be treated for purposes of this subsection as if such zone were a single customs warehouse.",
    "Subparagraphs (B) and (C) shall not apply to any article which is shown to the satisfaction of the Secretary to be destined for export.",
    "In the case of distilled spirits, wines, and beer which are brought into the United States (other than in bulk containers) from Puerto Rico, the last day for payment of tax shall be the 14th day after the last day of the semimonthly period during which the article is brought into the United States.",
    "Except as provided in clause (ii), in the case of any taxpayer who reasonably expects to be liable for not more than $50,000 in taxes imposed with respect to distilled spirits, wines, and beer under subparts A, C, and D and section 7652 for the calendar year and who was liable for not more than $50,000 in such taxes in the preceding calendar year, the last day for the payment of tax on withdrawals, removals, and entries (and articles brought into the United States from Puerto Rico) shall be the 14th day after the last day of the calendar quarter during which the action giving rise to the imposition of such tax occurs.",
    "In the case of any taxpayer who reasonably expects to be liable for not more than $1,000 in taxes imposed with respect to distilled spirits, wines, and beer under subparts A, C, and D and section 7652 for the calendar year and who was liable for not more than $1,000 in such taxes in the preceding calendar year, the last day for the payment of tax on withdrawals, removals, and entries (and articles brought into the United States from Puerto Rico) shall be the 14th day after the last day of the calendar year.",
    "Subparagraph (A)(i) shall not apply to any taxpayer for any portion of the calendar year following the first date on which the aggregate amount of tax due under subparts A, C, and D and section 7652 from such taxpayer during such calendar year exceeds $50,000, and any tax under such subparts which has not been paid on such date shall be due on the 14th day after the last day of the semimonthly period in which such date occurs.",
    "Subparagraph (A)(ii) shall not apply to any taxpayer for any portion of the calendar year following the first date on which the aggregate amount of tax due under subparts A, C, and D and section 7652 from such taxpayer during such calendar year exceeds $1,000, and any tax under such subparts which has not been paid on such date shall be due on the 14th day after the last day of the calendar quarter in which such date occurs.",
    "For purposes of this paragraph, the term “calendar quarter” means the three-month period ending on March 31, June 30, September 30, or December 31.",
    "Notwithstanding the preceding provisions of this subsection, the taxes on distilled spirits, wines, and beer for the period beginning on September 16 and ending on September 26 shall be paid not later than September 29.",
    "The requirement of subparagraph (A) shall be treated as met if the amount paid not later than September 29 is not less than 11 ⁄ 15 of the taxes on distilled spirits, wines, and beer for the period beginning on September 1 and ending on September 15.",
    "In the case of payments not required to be made by electronic funds transfer, subparagraphs (A) and (B) shall be applied by substituting “September 25” for “September 26”, “September 28” for “September 29”, and “⅔” for “ 11 ⁄ 15 ”.",
    "Notwithstanding section 7503, if, but for this paragraph, the due date under this subsection for payment of tax would fall on a Saturday, Sunday, or a legal holiday (within the meaning of section 7503), such due date shall be the immediately preceding day which is not a Saturday, Sunday, or such a holiday (or the immediately following day where the due date described in paragraph (5) falls on a Sunday).",
    "Any person who in any 12-month period ending December 31, was liable for a gross amount equal to or exceeding $5,000,000 in taxes imposed on distilled spirits, wines, or beer by sections 5001, 5041, and 5051 (or 7652), respectively, shall pay such taxes during the succeeding calendar year by electronic fund transfer to a Federal Reserve Bank.",
    "The term “electronic fund transfer” means any transfer of funds, other than a transaction originated by check, draft, or similar paper instrument, which is initiated through an electronic terminal, telephonic instrument, or computer or magnetic tape so as to order, instruct, or authorize a financial institution to debit or credit an account.",
    "In the case of a controlled group of corporations, all corporations which are component members of such group shall be treated as 1 taxpayer. For purposes of the preceding sentence, the term “controlled group of corporations” has the meaning given to such term by subsection (a) of section 1563, except that “more than 50 percent” shall be substituted for “at least 80 percent” each place it appears in such subsection.",
    "Under regulations prescribed by the Secretary, principles similar to the principles of subparagraph (A) shall apply to a group of persons under common control where 1 or more of such persons is not a corporation."]
  -- US:5062
  | .taxExportReturns =>
    ["Under such regulations as the Secretary may prescribe, the amount of any internal revenue tax erroneously or illegally collected in respect to exported articles may be refunded to the exporter of the article, instead of to the manufacturer, if the manufacturer waives any claim for the amount so to be refunded.",
    "On the exportation of distilled spirits or wines manufactured, produced, bottled, or packaged in casks or other bulk containers in the United States on which an internal revenue tax has been paid or determined, and which are contained in any cask or other bulk container, or in bottles packed in cases or other containers, there shall be allowed, under regulations prescribed by the Secretary, a drawback equal in amount to the tax found to have been paid or determined on such distilled spirits or wines. In the case of distilled spirits, the preceding sentence shall not apply unless the claim for drawback is filed by the bottler or packager of the spirits and unless such spirits have been marked, especially for export, under regulations prescribed by the Secretary. The Secretary is authorized to prescribe regulations governing the determination and payment or crediting of drawback of internal revenue tax on spirits and wines eligible for drawback under this subsection, including the requirements of such notices, bonds, bills of lading, and other evidence indicating payment or determination of tax and exportation as shall be deemed necessary.",
    "Upon the exportation of imported distilled spirits, wines, and beer upon which the duties and internal revenue taxes have been paid or determined incident to their importation into the United States, and which have been found after entry to be unmerchantable or not to conform to sample or specifications, and which have been returned to customs custody, the Secretary shall, under such regulations as he shall prescribe, refund, remit, abate, or credit, without interest, to the importer thereof, the full amount of the internal revenue taxes paid or determined with respect to such distilled spirits, wines, or beer.",
    "At the option of the importer, such imported distilled spirits, wines, and beer, after return to customs custody, may be destroyed under customs supervision and the importer thereof granted relief in the same manner and to the same extent as provided in this subsection upon exportation."]
  -- US:5064
  | .beverageDisaster =>
    ["The Secretary, under such regulations as he may prescribe, shall pay (without interest) an amount equal to the amount of the internal revenue taxes paid or determined and customs duties paid on distilled spirits, wines, and beer previously withdrawn, which were lost, rendered unmarketable, or condemned by a duly authorized official by reason of—",
    "fire, flood, casualty, or other disaster, or",
    "breakage, destruction, or other damage (but not including theft) resulting from vandalism or malicious mischief,",
    "if such disaster or damage occurred in the United States and if such distilled spirits, wines, or beer were held and intended for sale at the time of such disaster or other damage. The payments provided for in this section shall be made to the person holding such distilled spirits, wines, or beer for sale at the time of such disaster or other damage.",
    "No claim shall be allowed under this section unless—",
    "filed within 6 months after the date on which such distilled spirits, wines, or beer were lost, rendered unmarketable, or condemned by a duly authorized official, and",
    "the claimant furnishes proof satisfactory to the Secretary that the claimant—",
    "was not indemnified by any valid claim of insurance or otherwise in respect of the tax, or tax and duty, on the distilled spirits, wines, or beer covered by the claim; and",
    "is entitled to payment under this section.",
    "Except as provided in paragraph (3)(A), no claim of less than $250 shall be allowed under this section with respect to any disaster or other damage (as the case may be).",
    "If the President has determined under the Robert T. Stafford Disaster Relief and Emergency Assistance Act that a “major disaster” (as defined in such Act) has occurred in any part of the United States, and if the disaster referred to in subsection (a)(1) occurs in such part of the United States by reason of such major disaster, then—",
    "paragraph (2) shall not apply, and",
    "the filing period set forth in paragraph (1)(A) shall not expire before the day which is 6 months after the date on which the President makes the determination that such major disaster has occurred.",
    "Claims under this section shall be filed under such regulations as the Secretary shall prescribe.",
    "When the Secretary has made payment under this section in respect of the tax, or tax and duty, on the distilled spirits, wines, or beer condemned by a duly authorized official or rendered unmarketable, such distilled spirits, wines, or beer shall be destroyed under such supervision as the Secretary may prescribe, unless such distilled spirits, wines, or beer were previously destroyed under supervision satisfactory to the Secretary.",
    "The provisions of this section shall not be applicable in respect of distilled spirits, wines, and beer of Puerto Rican manufacture brought into the United States and so lost or rendered unmarketable or condemned.",
    "All provisions of law, including penalties, applicable in respect of internal revenue taxes on distilled spirits, wines, and beer shall, insofar as applicable and not inconsistent with this section, be applied in respect of the payments provided for in this section to the same extent as if such payments constituted refunds of such taxes."]
  -- US:5066
  | .diplomaticEntry =>
    ["Under such regulations as the Secretary may prescribe, bottled distilled spirits may be withdrawn from bonded premises as provided in section 5214(a)(4) for transfer to customs bonded warehouses in which imported distilled spirits are permitted to be stored in bond for entry therein pending withdrawal therefrom as provided in subsection (b). For the purposes of this chapter, the withdrawal of distilled spirits from bonded premises under the provisions of this paragraph shall be treated as a withdrawal for exportation and all provisions of law applicable to distilled spirits withdrawn for exportation under the provisions of section 5214(a)(4) shall apply with respect to spirits withdrawn under this paragraph.",
    "Under such regulations as the Secretary may prescribe, distilled spirits marked especially for export under the provisions of section 5062(b) may be shipped to a customs bonded warehouse in which imported distilled spirits are permitted to be stored, and entered in such warehouses pending withdrawal therefrom as provided in subsection (b), and the provisions of this chapter shall apply in respect of such distilled spirits as if such spirits were for exportation.",
    "For the purposes of this chapter, distilled spirits entered into a customs bonded warehouse as provided in this subsection shall be deemed exported at the time so entered.",
    "Notwithstanding any other provisions of law, distilled spirits entered into customs bonded warehouses under the provisions of subsection (a) may, under such regulations as the Secretary may prescribe, be withdrawn from such warehouses for consumption in the United States by and for the official or family use of such foreign governments, organizations, and individuals who are entitled to withdraw imported distilled spirits from such warehouses free of tax. Distilled spirits transferred to customs bonded warehouses under the provisions of this section shall be entered, stored, and accounted for in such warehouses under such regulations and bonds as the Secretary may prescribe, and may be withdrawn therefrom by such governments, organizations, and individuals free of tax under the same conditions and procedures as imported distilled spirits.",
    "Distilled spirits entered into customs bonded warehouses as authorized by this section may be withdrawn therefrom for domestic use, in which event they shall be treated as American goods exported and returned.",
    "No distilled spirits withdrawn from customs bonded warehouses or otherwise brought into the United States free of tax for the official or family use of such foreign governments, organizations, or individuals as are authorized to obtain distilled spirits free of tax shall be sold, or shall be disposed of or possessed for any use other than an authorized use. The provisions of section 5001(a)(4) are hereby extended and made applicable to any person selling, disposing of, or possessing any distilled spirits in violation of the preceding sentence, and to the distilled spirits involved in any such violation."]
  -- US:5114
  | .flavorDeduction =>
    ["In the case of distilled spirits on which the tax has been paid or determined, and which have been used as provided in this subpart, a drawback shall be allowed on each proof gallon at a rate of $1 less than the rate at which the distilled spirits tax has been paid or determined.",
    "Such drawback shall be due and payable quarterly upon filing of a proper claim with the Secretary; except that, where any person entitled to such drawback shall elect in writing to file monthly claims therefor, such drawback shall be due and payable monthly upon filing of a proper claim with the Secretary. The Secretary may require persons electing to file monthly drawback claims to file with him a bond or other security in such amount and with such conditions as he shall by regulations prescribe. Any such election may be revoked on filing of notice thereof with the Secretary. No claim under this subpart shall be allowed unless filed with the Secretary within the 6 months next succeeding the quarter in which the distilled spirits covered by the claim were used as provided in this subpart.",
    "No claim for drawback under this section shall be denied in the case of a failure to comply with any requirement imposed under this subpart or any rule or regulation issued thereunder upon the claimant’s establishing to the satisfaction of the Secretary that distilled spirits on which the tax has been paid or determined were in fact used in the manufacture or production of medicines, medicinal preparations, food products, flavors, flavoring extracts, or perfume, which were unfit for beverage purposes.",
    "In the case of a failure to comply with any requirement imposed under this subpart or any rule or regulation issued thereunder, the claimant shall be liable for a penalty of $1,000 for each failure to comply unless it is shown that the failure to comply was due to reasonable cause.",
    "The aggregate amount of the penalties imposed under subparagraph (A) for failures described in paragraph (1) in respect of any claim shall not exceed the amount of such claim (determined without regard to subparagraph (A)).",
    "The penalty imposed by paragraph (2) shall be assessed, collected, and paid in the same manner as taxes, as provided in section 6665(a)."]
  -- US:5708
  | .leafDisaster =>
    ["Where the President has determined under the Robert T. Stafford Disaster Relief and Emergency Assistance Act, that a “major disaster” as defined in such Act has occurred in any part of the United States, the Secretary shall pay (without interest) an amount equal to the amount of the internal revenue taxes paid or determined and customs duties paid on tobacco products and cigarette papers and tubes removed, which were lost, rendered unmarketable, or condemned by a duly authorized official by reason of such disaster occurring in such part of the United States on and after the effective date of this section, if such tobacco products or cigarette papers or tubes were held and intended for sale at the time of such disaster. The payments authorized by this section shall be made to the person holding such tobacco products or cigarette papers or tubes for sale at the time of the disaster.",
    "No claim shall be allowed under this section unless—",
    "filed within 6 months after the date on which the President makes the determination that the disaster referred to in subsection (a) has occurred; and",
    "the claimant furnishes proof to the satisfaction of the Secretary that—",
    "he was not indemnified by any valid claim of insurance or otherwise in respect of the tax, or tax and duty, on the tobacco products or cigarette papers or tubes covered by the claim, and",
    "he is entitled to payment under this section.",
    "Claims under this section shall be filed under such regulations as the Secretary shall prescribe.",
    "Before the Secretary makes payment under this section in respect of the tax, or tax and duty, on the tobacco products or cigarette papers or tubes condemned by a duly authorized official or rendered unmarketable, such tobacco products or cigarette papers or tubes shall be destroyed under such supervision as the Secretary may prescribe, unless such tobacco products or cigarette papers or tubes were previously destroyed under supervision satisfactory to the Secretary.",
    "All provisions of law, including penalties, applicable in respect of internal revenue taxes on tobacco products and cigarette papers and tubes shall, insofar as applicable and not inconsistent with this section, be applied in respect of the payments provided for in this section to the same extent as if such payments constituted refunds of such taxes."]
  -- US:5042
  | .productAllowance =>
    ["Subject to regulations prescribed by the Secretary, the noneffervescent product of the normal alcoholic fermentation of apple juice only, which is produced at a place other than a bonded wine cellar and without the use of preservative methods or materials, and which is sold or offered for sale as cider and not as wine or as a substitute for wine, shall not be subject to tax as wine nor to the provisions of subchapter F.",
    "Subject to regulations prescribed by the Secretary—",
    "Any adult may, without payment of tax, produce wine for personal or family use and not for sale.",
    "The aggregate amount of wine exempt from tax under this paragraph with respect to any household shall not exceed—",
    "200 gallons per calendar year if there are 2 or more adults in such household, or",
    "100 gallons per calendar year if there is only 1 adult in such household.",
    "For purposes of this paragraph, the term “adult” means an individual who has attained 18 years of age, or the minimum age (if any) established by law applicable in the locality in which the household is situated at which wine may be sold to individuals, whichever is greater.",
    "Subject to regulations prescribed by the Secretary, any scientific university, college of learning, or institution of scientific research may produce, receive, blend, treat, and store wine, without payment of tax, for experimental or research use but not for consumption (other than organoleptical tests) or sale, and may receive such wine spirits without payment of tax as may be necessary for such production.",
    "For provisions relating to exemption of tax on losses of wine (including losses by theft or authorized destruction), see section 5370.",
    "For provisions exempting from tax samples of wine, see section 5372.",
    "For provisions authorizing withdrawals of wine free of tax or without payment of tax, see section 5362."]
  -- US:5043
  | .taxpayerForWine =>
    ["The taxes on wine provided for in this subpart shall be paid—",
    "In the case of wines removed from any bonded wine cellar, by the proprietor of such bonded wine cellar; except that—",
    "in the case of any transfer of wine in bond as authorized under the provisions of section 5362(b), the liability for payment of the tax shall become the liability of the transferee from the time of removal of the wine from the transferor’s premises, and the transferor shall thereupon be relieved of such liability; and",
    "in the case of any wine withdrawn by a person other than such proprietor without payment of tax as authorized under the provisions of section 5362(c), the liability for payment of the tax shall become the liability of such person from the time of the removal of the wine from the bonded wine cellar, and such proprietor shall thereupon be relieved of such liability.",
    "In the case of foreign wines which are not transferred to a bonded wine cellar free of tax under section 5364, by the importer thereof.",
    "Immediately, in the case of any wine produced, imported, received, removed, or possessed otherwise than as authorized by law, by any person producing, importing, receiving, removing, or possessing such wine; and all such persons shall be jointly and severally liable for such tax with each other as well as with any proprietor, transferee, or importer who may be liable for the tax under this subsection.",
    "The taxes on wines shall be paid in accordance with section 5061."]
  -- US:5044
  | .returnedWine =>
    ["In the case of any wine removed from a bonded wine cellar and returned to bond under section 5361—",
    "any tax imposed by section 5041 shall, if paid, be refunded or credited, without interest, to the proprietor of the bonded wine cellar to which such wine is delivered; or",
    "if any tax so imposed has not been paid, the person liable for the tax may be relieved of liability therefor,",
    "under such regulations as the Secretary may prescribe. Such regulations may provide that claim for refund or credit under paragraph (1), or relief from liability under paragraph (2), may be made only with respect to minimum quantities specified in such regulations. The burden of proof in all such cases shall be on the applicant.",
    "No claim under subsection (a) shall be allowed unless filed within 6 months after the date of the return of the wine to bond.",
    "All provisions of this chapter applicable to wine in bond on the premises of a bonded wine cellar and to removals thereof shall be applicable to wine returned to bond under the provisions of this section."]
  -- US:5053
  | .breweryExemption =>
    ["Beer may be removed from the brewery, without payment of tax, for export, in such containers and under such regulations, and on the giving of such notices, entries, and bonds and other security, as the Secretary may by regulations prescribe.",
    "When beer has become sour or damaged, so as to be incapable of use as such, a brewer may remove the same from his brewery without payment of tax, for manufacturing purposes, under such regulations as the Secretary may prescribe.",
    "Beer may be removed from the brewery, without payment of tax, for laboratory analysis, subject to such limitations and under such regulations as the Secretary may prescribe.",
    "Under such conditions and regulations as the Secretary may prescribe, beer may be removed from the brewery without payment of tax for use in research, development, or testing (other than consumer testing or other market analysis) of processes, systems, materials, or equipment relating to beer or brewery operations.",
    "Subject to regulation prescribed by the Secretary, any adult may, without payment of tax, produce beer for personal or family use and not for sale. The aggregate amount of beer exempt from tax under this subsection with respect to any household shall not exceed—",
    "200 gallons per calendar year if there are 2 or more adults in such household, or",
    "100 gallons per calendar year if there is only 1 adult in such household.",
    "For purposes of this subsection, the term “adult” means an individual who has attained 18 years of age, or the minimum age (if any) established by law applicable in the locality in which the household is situated at which beer may be sold to individuals, whichever is greater.",
    "Subject to such regulations as the Secretary may prescribe, beer may be removed from a brewery without payment of tax to any distilled spirits plant for use as distilling material.",
    "Subject to such regulations as the Secretary may prescribe—",
    "beer may be withdrawn from the brewery without payment of tax for transfer to any customs bonded warehouse for entry pending withdrawal therefrom as provided in subparagraph (B), and",
    "beer entered into any customs bonded warehouse under subparagraph (A) may be withdrawn for consumption in the United States by, and for the official and family use of, such foreign governments, organizations, and individuals as are entitled to withdraw imported beer from such warehouses free of tax.",
    "Beer transferred to any customs bonded warehouse under subparagraph (A) shall be entered, stored, and accounted for in such warehouse under such regulations and bonds as the Secretary may prescribe, and may be withdrawn therefrom by such governments, organizations, and individuals free of tax under the same conditions and procedures as imported beer.",
    "Rules similar to the rules of paragraphs (2) and (3) of section 5362(e) shall apply for purposes of this subsection.",
    "Subject to such regulations as the Secretary may prescribe, beer may be removed from the brewery without payment of tax for destruction.",
    "For exemption as to supplies for certain vessels and aircraft, see section 309 of the Tariff Act of 1930, as amended ( 19 U.S.C. 1309 )."]
  -- US:5054
  | .beerCollection =>
    ["Except as provided in paragraph (3), the tax imposed by section 5051 on beer produced in the United States, or imported into the United States and transferred to a brewery free of tax under section 5418, shall be determined at the time it is removed for consumption or sale, and shall be paid by the brewer thereof in accordance with section 5061.",
    "Except as provided in paragraph (4), the tax imposed by section 5051 on beer imported into the United States and not transferred to a brewery free of tax under section 5418 shall be determined at the time of the importation thereof, or, if entered for warehousing, at the time of removal from the 1st such warehouse.",
    "The tax on any beer produced in the United States shall be due and payable immediately upon production unless—",
    "such beer is produced in a brewery qualified under the provisions of subchapter G, or",
    "such production is exempt from tax under section 5053(e) (relating to beer for personal or family use).",
    "Beer smuggled or brought into the United States unlawfully shall, for purposes of this chapter, be held to be imported into the United States, and the internal revenue tax shall be due and payable at the time of such importation.",
    "Beer which has been removed for consumption or sale and is thereafter returned to the brewery shall be subject to all provisions of this chapter relating to beer prior to removal for consumption or sale, including the tax imposed by section 5051. The tax on any such returned beer which is again removed for consumption or sale shall be determined and paid without respect to the tax which was determined at the time of prior removal of the beer for consumption or sale.",
    "All administrative and penal provisions of this title, insofar as applicable, shall apply to any tax imposed by section 5051."]
  -- US:5056
  | .beerRecoveries =>
    ["Any tax paid by any brewer on beer removed for consumption or sale may be refunded or credited to the brewer, without interest, or if the tax has not been paid, the brewer may be relieved of liability therefor, under such regulations as the Secretary may prescribe, if such beer is returned to any brewery of the brewer or is destroyed under the supervision required by such regulations. In determining the amount of tax due on beer removed on any day, the quantity of beer returned to the same brewery from which removed shall be allowed, under such regulations as the Secretary may prescribe, as an offset against or deduction from the total quantity of beer removed from that brewery on the day of such return.",
    "Subject to regulations prescribed by the Secretary, the tax paid by any brewer on beer removed for consumption or sale may be refunded or credited to the brewer, without interest, or if the tax has not been paid, the brewer may be relieved of liability therefor, if such beer is lost, whether by theft or otherwise, or is destroyed or otherwise rendered unmerchantable by fire, casualty, or act of God before the transfer of title thereto to any other person. In any case in which beer is lost or destroyed, whether by theft or otherwise, the Secretary may require the brewer to file a claim for relief from the tax and submit proof as to the cause of such loss. In every case where it appears that the loss was by theft, the first sentence shall not apply unless the brewer establishes to the satisfaction of the Secretary that such theft occurred before removal from the brewery and occurred without connivance, collusion, fraud, or negligence on the part of the brewer, consignor, consignee, bailee, or carrier, or the employees or agents of any of them.",
    "Any tax paid by any brewer on beer removed for consumption or sale may be refunded or credited to the brewer, without interest, or if the tax has not been paid, the brewer may be relieved of liability therefor, under regulations as the Secretary may prescribe, if such beer is received on the bonded premises of a distilled spirits plant pursuant to the provisions of section 5222(b)(2), for use in the production of distilled spirits.",
    "No claim under this section shall be allowed (1) unless filed within 6 months after the date of the return, loss, destruction, rendering unmerchantable, or receipt on the bonded premises of a distilled spirits plant or (2) if the claimant was indemnified by insurance or otherwise in respect of the tax."]
  -- US:5362
  | .cellarRemoval =>
    ["Wine may be withdrawn from bonded wine cellars on payment or determination of the tax thereon, under such regulations as the Secretary shall prescribe.",
    "Wine on which the tax has not been paid or determined may, under such regulations as the Secretary shall prescribe, be transferred in bond between bonded premises.",
    "Any wine transferred to the bonded premises of a distilled spirits plant—",
    "may be used in the manufacture of a distilled spirits product, and",
    "may not be removed from such bonded premises for consumption or sale as wine.",
    "The liability for tax on wine transferred to the bonded premises of a distilled spirits plant pursuant to paragraph (1) shall (except as otherwise provided by law) continue until the wine is used in a distilled spirits product.",
    "For purposes of this chapter, the removal of wine for transfer in bond between bonded premises shall not be treated as a removal for consumption or sale.",
    "For purposes of this subsection, the term “bonded premises” means a bonded wine cellar or the bonded premises of a distilled spirits plant.",
    "Wine on which the tax has not been paid or determined may, under such regulations and bonds as the Secretary may deem necessary to protect the revenue, be withdrawn from bonded wine cellars—",
    "without payment of tax for export by the proprietor or by any authorized exporter;",
    "without payment of tax for transfer to any foreign-trade zone;",
    "without payment of tax for use of certain vessels and aircraft as authorized by law;",
    "without payment of tax for transfer to any customs bonded warehouse;",
    "without payment of tax for use in the production of vinegar;",
    "without payment of tax for use in distillation in any distilled spirits plant authorized to produce distilled spirits;",
    "free of tax for experimental or research purposes by any scientific university, college of learning, or institution of scientific research;",
    "free of tax for use by or for the account of the proprietor or his agents for analysis or testing, organoleptic or otherwise; and",
    "free of tax for use by the United States or any agency thereof, and for use for analysis, testing, research, or experimentation by the governments of the several States and the District of Columbia or of any political subdivision thereof or by any agency of such governments. No bond shall be required of any such government or agency under this paragraph.",
    "Under such regulations as the Secretary may deem necessary to protect the revenue, wine, or wine products made from wine, when rendered unfit for beverage use, on which the tax has not been paid or determined, may be withdrawn from bonded wine cellars free of tax. The wine or wine products to be so withdrawn may be treated with methods or materials which render such wine or wine products suitable for their intended use. No wine or wine products so withdrawn shall contain more than 21 percent of alcohol by volume, or be used in the compounding of distilled spirits or wine for beverage use or in the manufacture of any product intended to be used in such compounding.",
    "Notwithstanding any other provision of law, wine entered into customs bonded warehouses under subsection (c)(4) may, under such regulations as the Secretary may prescribe, be withdrawn from such warehouses for consumption in the United States by and for the official or family use of such foreign governments, organizations, and individuals who are entitled to withdraw imported wines from such warehouses free of tax. Wines transferred to customs bonded warehouses under subsection (c)(4) shall be entered, stored, and accounted for in such warehouses under such regulations and bonds as the Secretary may prescribe, and may be withdrawn therefrom by such governments, organizations, and individuals free of tax under the same conditions and procedures as imported wines.",
    "Wine entered into customs bonded warehouses under subsection (c)(4) for purposes of removal under paragraph (1) may be withdrawn therefrom for domestic use. Wines so withdrawn shall be treated as American goods exported and returned.",
    "Wine withdrawn from customs bonded warehouses or otherwise brought into the United States free of tax for the official or family use of foreign governments, organizations, or individuals authorized to obtain wine free of tax shall not be sold and shall not be disposed of or possessed for any use other than an authorized use. The provisions of paragraphs (1)(B) and (3) of section 5043(a) are hereby extended and made applicable to any person selling, disposing of, or possessing any wine in violation of the preceding sentence, and to the wine involved in any such violation."]
  -- US:5370
  | .lostInCellar =>
    ["No tax shall be collected in respect of any wines lost or destroyed while in bond, except that tax shall be collected—",
    "In the case of loss by theft, unless the Secretary shall find that the theft occurred without connivance, collusion, fraud, or negligence on the part of the proprietor or other person responsible for the tax, or the owner, consignor, consignee, bailee, or carrier, or the agents or employees of any of them; and",
    "In the case of voluntary destruction, unless the wine was destroyed under Government supervision, or on such adequate notice to, and approval by, the Secretary as regulations shall provide.",
    "In any case in which the wine is lost or destroyed, whether by theft or otherwise, the Secretary may require by regulations the proprietor of the bonded wine cellar or other person liable for the tax to file a claim for relief from the tax and submit proof as to the cause of such loss. In every case where it appears that the loss was by theft, the burden shall be on the proprietor or other person liable for the tax to establish to the satisfaction of the Secretary, that such loss did not occur as the result of connivance, collusion, fraud, or negligence on the part of the proprietor, owner, consignor, consignee, bailee, or carrier, or the agents or employees of any of them."]
  -- US:5373
  | .cellarWineSpirit =>
    ["The wine spirits authorized to be used in wine production shall be brandy or wine spirits produced in a distilled spirits plant (with or without the use of water to facilitate extraction and distillation) exclusively from—",
    "fresh or dried fruit, or their residues,",
    "the wine or wine residues, therefrom, or",
    "special natural wine under such conditions as the Secretary may by regulations prescribe;",
    "except that where, in the production of natural wine or special natural wine, sugar has been used, the wine or the residuum thereof may not be used if the unfermented sugars therein have been refermented. Such wine spirits shall not be reduced with water from distillation proof, nor be distilled, unless regulations otherwise provide, at less than 140 degrees of proof (except that commercial brandy aged in wood for a period of not less than 2 years, and barreled at not less than 100 degrees of proof, shall be deemed wine spirits for the purpose of this subsection).",
    "The proprietor of any bonded wine cellar may withdraw and receive wine spirits without payment of tax from the bonded premises of any distilled spirits plant, or from any bonded wine cellar as provided in paragraph (2), for use in the production of natural wine, for addition to concentrated or unconcentrated juice for use in wine production, or for such other uses as may be authorized in this subchapter.",
    "Wine spirits so withdrawn, and not used in wine production or as otherwise authorized in this subchapter, may, as provided by regulations prescribed by the Secretary, be transferred to the bonded premises of any distilled spirits plant or bonded wine cellar, or may be taxpaid and removed as provided by law.",
    "On such use, transfer, or taxpayment, the Secretary shall credit the proprietor with the amount of wine spirits so used or transferred or taxpaid and, in addition, with such portion of wine spirits so withdrawn as may have been lost either in transit or on the bonded wine cellar premises, to the extent allowable under section 5008(a). Where the proprietor has used wine spirits in actual wine production but in violation of the requirements of this subchapter, the Secretary shall also extend such credit to the wine spirits so used if the proprietor satisfactorily shows that such wine spirits were not knowingly used in violation of law.",
    "Suitable samples of brandy or wine spirits may, under regulations prescribed by the Secretary, be withdrawn free of tax from the bonded premises of any distilled spirits plant, bonded wine cellar, or authorized experimental premises, for analysis or testing.",
    "When the Secretary deems such removal and use will not jeopardize the revenue nor unduly increase administrative supervision, distillates containing aldehydes may, under such regulations as the Secretary may prescribe, be removed without payment of tax from the bonded premises of a distilled spirits plant to an adjacent bonded wine cellar and used therein in fermentation of wine to be used as distilling material at the distilled spirits plant from which such unfinished distilled spirits were removed."]
  -- US:5414
  | .beerTransfer =>
    ["Beer may be removed from one brewery to another brewery, without payment of tax, and may be mingled with beer at the receiving brewery, subject to such conditions, including payment of the tax, and in such containers, as the Secretary by regulations shall prescribe, which shall include—",
    "any removal from one brewery to another brewery belonging to the same brewer,",
    "any removal from a brewery owned by one corporation to a brewery owned by another corporation when—",
    "one such corporation owns the controlling interest in the other such corporation, or",
    "the controlling interest in each such corporation is owned by the same person or persons, and",
    "any removal from one brewery to another brewery when—",
    "the proprietors of transferring and receiving premises are independent of each other and neither has a proprietary interest, directly or indirectly, in the business of the other, and",
    "the transferor has divested itself of all interest in the beer so transferred and the transferee has accepted responsibility for payment of the tax.",
    "For purposes of subsection (a)(3), such relief from liability shall be effective from the time of removal from the transferor’s premises, or from the time of divestment of interest, whichever is later."]
  -- US:5101
  | .equipmentNotice =>
    ["The Secretary may, pursuant to regulations, require any person who manufactures any still, boiler, or other vessel to be used for the purpose of distilling, to give written notice, before the still, boiler, or other vessel is removed from the place of manufacture, setting forth by whom it is to be used, its capacity, and the time of removal from the place of manufacture.",
    "The Secretary may, pursuant to regulations, require that no still, boiler, or other vessel be set up without the manufacturer of the still, boiler, or other vessel first giving written notice to the Secretary of that purpose.",
    "For penalty and forfeiture for failure to give notice of manufacture, or for setting up a still without first giving notice, when required by the Secretary, see sections 5615(2) and 5687.",
    "For penalty and forfeiture for failure to register still or distilling apparatus when set up, see section 5601(a)(1) and 5615(1)."]
  -- US:5171
  | .spiritEstablishment =>
    ["Except as otherwise provided by law, operations as a distiller, warehouseman, or processor may be conducted only on the bonded premises of a distilled spirits plant by a person who is qualified under this subchapter.",
    "A distilled spirits plant may be established only by a person who intends to conduct at such plant operations as a distiller, as a warehouseman, or as both.",
    "Each person shall, before commencing operations at a distilled spirits plant (and at such other times as the Secretary may by regulations prescribe), make application to the Secretary for, and receive notice of, the registration of such plant.",
    "No operation in addition to those set forth in the application made pursuant to paragraph (1) may be conducted at a distilled spirits plant until the person has made application to the Secretary for, and received notice of, the registration of such additional operation.",
    "The Secretary may by regulations prescribe for each type of operation minimum capacity and level of activity requirements for qualifying premises as a distilled spirits plant.",
    "No plant (or additional operation) shall be registered under this section until the applicant has complied with the requirements of law and regulations in relation to the qualification of such plant (or additional operation).",
    "Each person required to file an application for registration under subsection (c) whose distilled spirits operations (or any part thereof) are not required to be covered by a basic permit under the Federal Alcohol Administration Act (27 U.S.C. secs. 203 and 204) shall, before commencing the operations (or part thereof) not so covered, apply for and obtain a permit under this subsection from the Secretary to engage in such operations (or part thereof). Subsections (b), (c), (d), (e), (f), (g), and (h) of section 5271 are hereby made applicable to persons filing applications and permits required by or issued under this subsection.",
    "Paragraph (1) shall not apply to any agency of a State or political subdivision thereof or to any officer or employee of any such agency, and no such agency, officer, or employee shall be required to obtain a permit thereunder.",
    "For penalty for failure of a distiller or processor to file application for registration as required by this section, see section 5601(a)(2).",
    "For penalty for the filing of a false application by a distiller, warehouseman, or processor of distilled spirits, see section 5601(a)(3)."]
  -- US:5173
  | .producerBond =>
    ["Except as provided under section 5551(d), no person intending to establish a distilled spirits plant may commence operations at such plant unless such person has furnished bond covering operations at such plant.",
    "Except as provided under section 5551(d), no distilled spirits (other than distilled spirits withdrawn under section 5214 or 7510) may be withdrawn from bonded premises except on payment of tax unless the proprietor of the bonded premises has furnished bond covering such withdrawal.",
    "The bond required by paragraph (1) of subsection (a) shall meet the requirements of paragraph (1), (2), or (3) of this subsection:",
    "The bond covers operations at a single distilled spirits plant.",
    "The bond covers operations at a distilled spirits plant and at an adjacent bonded wine cellar.",
    "The bond covers operations at 2 or more distilled spirits plants (and adjacent bonded wine cellars) which—",
    "are located in the same geographical area (as designated in regulations prescribed by the Secretary), and",
    "are operated by the same person (or, in the case of a corporation, by such corporation and its controlled subsidiaries).",
    "The bond required by paragraph (2) of subsection (a) shall cover withdrawals from 1 or more bonded premises the operations at which could be covered by the same operations bond under subsection (b).",
    "Under regulations prescribed by the Secretary, the requirements of paragraphs (1) and (2) of subsection (a) shall be treated as met by a unit bond which covers both operations at, and withdrawals from, 1 or more bonded premises which could be covered by the same operations bond under subsection (b).",
    "Any bond furnished under this section shall be conditioned that the person furnishing the bond—",
    "will faithfully comply with all provisions of law and regulations relating to the activities covered by such bond, and",
    "will pay—",
    "all taxes imposed by this chapter, and",
    "all penalties incurred by, or fines imposed on, such person for violation of any such provision.",
    "Any bond furnished under this section shall contain such other terms and conditions as may be required by regulations prescribed by the Secretary.",
    "The penal sum of any bond shall be the amount determined under regulations prescribed by the Secretary.",
    "The Secretary shall by regulations prescribe a minimum amount and a maximum amount for each type of bond which may be furnished under this section.",
    "The total amount of any bond furnished under this section shall be available for the satisfaction of any liability incurred under the terms and conditions of such bond.",
    "For purposes of this section—",
    "In the case of any bond furnished under this section which covers withdrawals but not operations—",
    "such bond shall be in addition to the operations bond, and",
    "if distilled spirits are withdrawn under such bond, the operations bond shall no longer cover liability for payment of the tax on the spirits withdrawn.",
    "No wine cellar shall be treated as being adjacent to a distilled spirits plant unless—",
    "such distilled spirits plant is qualified under this subchapter for the production of distilled spirits, and",
    "such wine cellar and the distilled spirits plant are operated by the same person (or, in the case of a corporation, by such corporation and its controlled subsidiaries).",
    "In the case of any adjacent wine cellar, a bond furnished under this section which covers operations at such wine cellar shall be in lieu of any bond which would otherwise be required under section 5354 with respect to such wine cellar (other than supplemental bonds required under the second sentence of section 5354)."]
  -- US:5175
  | .exportSecurity =>
    ["No distilled spirits shall be withdrawn from bonded premises for exportation, or for transfer to a customs bonded warehouse, without payment of tax unless the exporter has furnished bond to cover such withdrawal under such regulations and conditions, and in such form and penal sum, as the Secretary may prescribe.",
    "In the case of distilled spirits withdrawn from bonded premises by the proprietor for exportation without payment of tax, the bond of such proprietor required to be furnished under paragraph (1) of section 5173(a) covering such premises shall cover such exportation, and subsection (a) shall not apply.",
    "The bonds given under subsection (a) shall be cancelled or credited and the bonds liable under subsection (b) credited if there is such proof of exportation as the Secretary may by regulations require."]
  -- US:5176
  | .replaceSurety =>
    ["New bonds shall be required under sections 5173 and 5175 in case of insolvency or removal of any surety, and may, at the discretion of the Secretary, be required in any other contingency affecting the validity or impairing the efficiency of such bond.",
    "If the proprietor of a distilled spirits plant fails or refuses to furnish a bond required under paragraph (1) of section 5173(a) or to renew the same, and neglects to immediately withdraw the spirits and pay the tax thereon, the Secretary shall proceed to collect the tax."]
  -- US:5177
  | .securityReferences =>
    ["The provisions of section 5551 shall be applicable to the bonds required by or given under sections 5173 and 5175.",
    "For deposit of United States bonds or notes in lieu of sureties, see section 9303 of title 31 , United States Code.",
    "For penalty and forfeiture for failure or refusal to give bond, or for giving false, forged, or fraudulent bond, or carrying on the business of a distiller without giving bond, see sections 5601(a)(4), 5601(a)(5), 5601(b), and 5615(3)."]
  -- US:5178
  | .coveredSite =>
    ["The premises of a distilled spirits plant shall be as described in the application required by section 5171(c). The Secretary shall prescribe such regulations relating to the location, construction, arrangement, and protection of distilled spirits plants as he deems necessary to facilitate inspection and afford adequate security to the revenue.",
    "No distilled spirits plant for the production of distilled spirits shall be located in any dwelling house, in any shed, yard, or inclosure connected with any dwelling house, or on board any vessel or boat, or on premises where beer or wine is made or produced, or liquors of any description are retailed, or on premises where any other business is carried on (except when authorized under subsection (b)).",
    "Notwithstanding any other provision of this chapter relating to distilled spirits plants the Secretary may approve the location, construction, arrangement, and method of operation of any establishment which was qualified to operate on the date preceding the effective date of this section if he deems that such location, construction, arrangement, and method of operation will afford adequate security to the revenue.",
    "Any person establishing a distilled spirits plant may, as described in his application for registration, produce distilled spirits from any source or substance.",
    "The distilling system shall be continuous and shall be so designed and constructed and so connected as to prevent the unauthorized removal of distilled spirits before their production gauge.",
    "The Secretary is authorized to order and require—",
    "such identification of, changes of, and additions to, distilling apparatus, connecting pipes, pumps, tanks, and any machinery connected with or used in or on the premises, and",
    "such fastenings, locks, and seals to be part of any of the stills, tubs, pipes, tanks, and other equipment, as he may deem necessary to facilitate inspection and afford adequate security to the revenue.",
    "Any person establishing a distilled spirits plant for the production of distilled spirits may, as described in the application for registration, warehouse bulk distilled spirits on the bonded premises of such plant.",
    "Distilled spirits plants for the bonded warehousing of bulk distilled spirits elsewhere than as described in subparagraph (A) may be established at the discretion of the Secretary by proprietors referred to in subparagraph (A) or by other persons under such regulations as the Secretary shall prescribe.",
    "Any person establishing a distilled spirits plant may, as described in the application for registration, process distilled spirits on the bonded premises of such plant.",
    "The Secretary may authorize the carrying on of such other businesses (not specifically prohibited by section 5601(a)(6)) on premises of distilled spirits plants, as he finds will not jeopardize the revenue. Such other businesses shall not be carried on until an application to carry on such business has been made to and approved by the Secretary.",
    "For provisions authorizing the Secretary to require installation of meters, tanks, and other apparatus, see section 5552.",
    "For penalty for distilling on prohibited premises, see section 5601(a)(6).",
    "For provisions relating to the bottling of distilled spirits labeled as alcohol, see section 5235.",
    "For provisions relating to the unauthorized use of distilled spirits in any manufacturing process, see section 5601(a)(9)."]
  -- US:5179
  | .setupRegistration =>
    ["Every person having in his possession or custody, or under his control, any still or distilling apparatus set up, shall register such still or apparatus with the Secretary immediately on its being set up, by subscribing and filing with the Secretary a statement, in writing, setting forth the particular place where such still or distilling apparatus is set up, the kind of still and its capacity, the owner thereof, his place of residence, and the purpose for which said still or distilling apparatus has been or is intended to be used (except that stills or distilling apparatus not used or intended to be used for the distillation, redistillation, or recovery of distilled spirits are not required to be registered under this section).",
    "For penalty and forfeiture provisions relating to unregistered stills, see sections 5601(a)(1) and 5615(1).",
    "For provisions requiring notification to set up a still, boiler, or other vessel for distilling, see section 5101(a)(2)."]
  -- US:5180
  | .producerSign =>
    ["Every person engaged in distilled spirits operations shall place and keep conspicuously on the outside of his place of business a sign showing the name of such person and denoting the business, or businesses, in which engaged. The sign required by this subsection shall be in such form and contain such information as the Secretary shall by regulations prescribe.",
    "For penalty and forfeiture relating to failure to post sign or improperly posting such sign, see section 5681."]
  -- US:5181
  | .fuelOperatingPermit =>
    ["On such application and bond and in such manner as the Secretary may prescribe by regulation, a person may establish a distilled spirits plant solely for the purpose of—",
    "producing, processing, and storing, and",
    "using or distributing,",
    "distilled spirits to be used exclusively for fuel use.",
    "In prescribing regulations under paragraph (1) and in carrying out the provisions of this section, the Secretary shall, to the greatest extent possible, take steps to—",
    "expedite all applications;",
    "establish a minimum bond; and",
    "generally encourage and promote (through regulation or otherwise) the production of alcohol for fuel purposes.",
    "The Secretary may by regulation provide for the waiver of any provision of this chapter (other than this section or any provision requiring the payment of tax) for any distilled spirits plant described in subsection (a) if the Secretary finds it necessary to carry out the provisions of this section.",
    "An application for an operating permit for an eligible distilled spirits plant shall be in such a form and manner, and contain such information, as the Secretary may by regulations prescribe; except that the Secretary shall, to the greatest extent possible, take steps to simplify the application so as to expedite the issuance of such permits.",
    "Within 15 days of receipt of an application under subparagraph (A), the Secretary shall send a written notice of receipt to the applicant, together with a statement as to whether the application meets the requirements of subparagraph (A). If such a notice is not sent and the applicant has a receipt indicating that the Secretary has received an application, paragraph (2) shall apply as if a written notice required by the preceding sentence, together with a statement that the application meets the requirements of subparagraph (A), had been sent on the 15th day after the date the Secretary received the application.",
    "If more than one application is submitted with respect to any eligible distilled spirits plant in any calendar quarter, the provisions of this section shall apply only to the first application submitted with respect to such plant during such quarter. For purposes of the preceding sentence, if a corrected or amended first application is filed, such application shall not be considered as a separate application, and the 15-day period referred to in subparagraph (A) shall commence with receipt of the corrected or amended application.",
    "In any case in which the Secretary under paragraph (1)(B) has notified an applicant of receipt of an application which meets the requirements of paragraph (1)(A), the Secretary shall make a determination as to whether such operating permit is to be issued, and shall notify the applicant of such determination, within 45 days of the date on which notice was sent under paragraph (1)(B).",
    "If the Secretary has not notified an applicant within the time prescribed under subparagraph (A), the application shall be treated as approved.",
    "If the Secretary determines under subparagraph (A) that a permit should not be issued—",
    "the Secretary shall include in the notice to the applicant of such determination under subparagraph (A) detailed reasons for such determination, and",
    "such determination shall not prejudice any further application for such operating permit.",
    "No bond shall be required for an eligible distilled spirits plant. For purposes of section 5212 and subsection (e)(2) of this section, the premises of an eligible distilled spirits plant shall be treated as bonded premises.",
    "The term “eligible distilled spirits plant” means a plant which is used to produce distilled spirits exclusively for fuel use and the production from which does not exceed 10,000 proof gallons per year.",
    "Distilled spirits produced under this section may be withdrawn free of tax from the bonded premises (and any premises which are not bonded by reason of subsection (c)(3)) of a distilled spirits plant exclusively for fuel use as provided in section 5214(a)(12).",
    "Distilled spirits produced under this section shall not be withdrawn, used, sold, or disposed of for other than fuel use.",
    "For protection of the revenue and under such regulations as the Secretary may prescribe, distilled spirits produced under this section shall, before withdrawal from the bonded premises of a distilled spirits plant, be rendered unfit for beverage use by the addition of substances which will not impair the quality of the spirits for fuel use.",
    "For purposes of this section, the term “distilled spirits” does not include distilled spirits produced from petroleum, natural gas, or coal."]
  -- US:5351
  | .authorizedCellar =>
    ["Any person establishing premises for the production, blending, cellar treatment, storage, bottling, packaging, or repackaging of untaxpaid wine (other than wine produced exempt from tax under section 5042), including the use of wine spirits in wine production, shall, before commencing operations, make application to the Secretary and, except as provided under section 5551(d), file bond and receive permission to operate.",
    "For purposes of this chapter—",
    "The term “bonded wine cellar” means any premises described in subsection (a), including any such premises established by a taxpayer described in section 5551(d).",
    "At the discretion of the Secretary, any bonded wine cellar that engages in production operations may be designated as a “bonded winery”."]
  -- US:5401
  | .brewerBond =>
    ["Every brewer shall, before commencing or continuing business, file with the officer designated for that purpose by the Secretary a notice in writing, in such form and containing such information as the Secretary shall by regulations prescribe as necessary to protect and insure collection of the revenue.",
    "Every brewer, on filing notice as provided by subsection (a) of his intention to commence business, shall execute a bond to the United States in such reasonable penal sum as the Secretary shall by regulation prescribe as necessary to protect and insure collection of the revenue. The bond shall be conditioned (1) that the brewer shall pay, or cause to be paid, as herein provided, the tax required by law on all beer, including all beer removed for transfer to the brewery from other breweries owned by him as provided in section 5414; (2) that he shall pay or cause to be paid the tax on all beer removed free of tax for export as provided in section 5053(a), which beer is not exported or returned to the brewery; and (3) that he shall in all respects faithfully comply, without fraud or evasion, with all requirements of law relating to the production and sale of any beer aforesaid. Once in every 4 years, or whenever required so to do by the Secretary, the brewer shall execute a new bond or a continuation certificate, in the penal sum prescribed in pursuance of this section, and conditioned as above provided, which bond or continuation certificate shall be in lieu of any former bond or bonds, or former continuation certificate or certificates, of such brewer in respect to all liabilities accruing after its approval. If the contract of surety between the brewer and the surety on an expiring bond or continuation certificate is continued in force between the parties for a succeeding period of not less than 4 years, the brewer may submit, in lieu of a new bond, a certificate executed, under penalties of perjury, by the brewer and the surety attesting to continuation of the bond, which certificate shall constitute a bond subject to all provisions of law applicable to bonds given pursuant to this section.",
    "Subsection (b) shall not apply to any taxpayer for any period described in section 5551(d)."]
  -- US:5402
  | .breweryPremises =>
    ["The brewery shall consist of the land and buildings described in the brewer’s notice. The continuity of the brewery must be unbroken except where separated by public passageways, streets, highways, waterways, or carrier rights-of-way, or partitions; and if parts of the brewery are so separated they must abut on the dividing medium and be adjacent to each other. Notwithstanding the preceding sentence, facilities under the control of the brewer for case packing, loading, or storing which are located within reasonable proximity to the brewery packaging facilities may be approved by the Secretary as a part of the brewery if the revenue will not be jeopardized thereby.",
    "For definition of brewer, see section 5052(d)."]
  -- US:5403
  | .breweryCitations =>
    ["For authority of Secretary to disapprove brewers’ bonds, see section 5551.",
    "For authority of Secretary to require the installation and use of meters, tanks, and other apparatus, see section 5552.",
    "For deposit of United States bonds or notes in lieu of sureties, see section 9303 of title 31 , United States Code."]
  -- US:5551
  | .treasuryBonds =>
    ["Except as provided under subsection (d), no individual, firm, partnership, corporation, or association, intending to commence or to continue the business of a distiller, warehouseman, processor, brewer, or winemaker, shall commence or continue the business of a distiller, warehouseman, processor, brewer, or winemaker until all bonds in respect of such a business, required by any provision of law, have been approved by the Secretary of the Treasury or the officer designated by him.",
    "The Secretary of the Treasury or any officer designated by him may disapprove any such bond or bonds if the individual, firm, partnership, or corporation, or association giving such bond or bonds, or owning, controlling, or actively participating in the management of the business of the individual, firm, partnership, corporation, or association giving such bond or bonds, shall have been previously convicted, in a court of competent jurisdiction, of—",
    "any fraudulent noncompliance with any provision of any law of the United States, if such provision related to internal revenue or customs taxation of distilled spirits, wines, or beer, or if such an offense shall have been compromised with the individual, firm, partnership, corporation, or association on payment of penalties or otherwise, or",
    "any felony under a law of any State, or the District of Columbia, or the United States, prohibiting the manufacture, sale, importation, or transportation of distilled spirits, wine, beer, or other intoxicating liquor.",
    "In case the disapproval is by an officer designated by the Secretary of the Treasury to approve or disapprove such bonds, the individual, firm, partnership, corporation, or association giving the bond may appeal from such disapproval to the Secretary of the Treasury or an officer designated by him to hear such appeals, and the disapproval of the bond by the Secretary of the Treasury or officer designated to hear such appeals shall be final.",
    "During any period to which subparagraph (A) of section 5061(d)(4) applies to a taxpayer (determined after application of subparagraph (B) thereof), such taxpayer shall not be required to furnish any bond covering operations or withdrawals of distilled spirits or wines for nonindustrial use or of beer.",
    "Any taxpayer for any period described in paragraph (1) shall be treated as if sufficient bond has been furnished for purposes of covering operations and withdrawals of distilled spirits or wines for nonindustrial use or of beer for purposes of any requirements relating to bonds under this chapter."]
  -- US:5121
  | .wholesaleBooks =>
    ["Every wholesale dealer in liquors who sells distilled spirits to other dealers shall keep daily a record of distilled spirits received and disposed of by him, in such form and at such place and containing such information, and shall submit correct summaries of such records to the Secretary at such time and in such form and manner, as the Secretary shall by regulations prescribe. Such dealer shall also submit correct extracts from or copies of such records, at such time and in such form and manner as the Secretary may by regulations prescribe; however, the Secretary may on application by such dealer, in accordance with such regulations, relieve him from this requirement until further notice, whenever the Secretary deems that the submission of such extracts or copies serves no useful purpose in law enforcement or in protection of the revenue.",
    "Every wholesale dealer in liquors and every wholesale dealer in beer shall provide and keep, at such place as the Secretary shall by regulations prescribe, a record in book form of all wines and beer received, showing the quantities thereof and from whom and the dates received, or shall keep all invoices of, and bills for, all wines and beer received.",
    "The provision of subsection (a) shall not apply to a State, to a political subdivision of a State, to the District of Columbia, or to liquor stores operated by any of them, if they maintain and make available for inspection by internal revenue officers such records as will enable such officers to trace all distilled spirits, wines, and beer received, and all distilled spirits disposed of by them. Such States, subdivisions, District, or liquor stores shall, upon the request of the Secretary, furnish him such transcripts, summaries and copies of their records with respect to distilled spirits as he shall require.",
    "For purposes of this part—",
    "The term “wholesale dealer in liquors” means any dealer (other than a wholesale dealer in beer) who sells, or offers for sale, distilled spirits, wines, or beer, to another dealer.",
    "The term “wholesale dealer in beer” means any dealer who sells, or offers for sale, beer, but not distilled spirits or wines, to another dealer.",
    "The term “dealer” means any person who sells, or offers for sale, any distilled spirits, wines, or beer.",
    "The sale, or offer for sale, of distilled spirits, wines, or beer, in quantities of 20 wine gallons or more to the same person at the same time, shall be presumptive evidence that the person making such sale, or offer for sale, is engaged in or carrying on the business of a wholesale dealer in liquors or a wholesale dealer in beer, as the case may be. Such presumption may be overcome by evidence satisfactorily showing that such sale, or offer for sale, was made to a person other than a dealer.",
    "For provisions requiring proprietors of distilled spirits plants to keep records and submit reports of receipts and dispositions of distilled spirits, see section 5207.",
    "For penalty for violation of subsection (a), see section 5603.",
    "For provisions relating to the preservation and inspection of records, and entry of premises for inspection, see section 5123."]
  -- US:5122
  | .retailBooks =>
    ["Every retail dealer in liquors and every retail dealer in beer shall provide and keep in his place of business a record in book form of all distilled spirits, wines, and beer received, showing the quantity thereof and from whom and the dates received, or shall keep all invoices of, and bills for, all distilled spirits, wines, and beer received.",
    "When he deems it necessary for law enforcement purposes or the protection of the revenue, the Secretary may by regulations require retail dealers in liquors and retail dealers in beer to keep records of the disposition of distilled spirits, wines, or beer, in such form or manner and of such quantities as the Secretary may prescribe.",
    "For purposes of this section—",
    "The term “retail dealer in liquors” means any dealer (other than a retail dealer in beer or a limited retail dealer) who sells, or offers for sale, distilled spirits, wines, or beer, to any person other than a dealer.",
    "The term “retail dealer in beer” means any dealer (other than a limited retail dealer) who sells, or offers for sale, beer, but not distilled spirits or wines, to any person other than a dealer.",
    "The term “limited retail dealer” means any fraternal, civic, church, labor, charitable, benevolent, or ex-servicemen’s organization making sales of distilled spirits, wine or beer on the occasion of any kind of entertainment, dance, picnic, bazaar, or festival held by it, or any person making sales of distilled spirits, wine or beer to the members, guests, or patrons of bona fide fairs, reunions, picnics, carnivals, or other similar outings, if such organization or person is not otherwise engaged in business as a dealer.",
    "The term “dealer” has the meaning given such term by section 5121(c)(3).",
    "For provisions relating to the preservation and inspection of records, and entry of premises for inspection, see section 5123."]
  -- US:5123
  | .preserveRecords =>
    ["Any records or other documents required to be kept under this part or regulations issued pursuant thereto shall be preserved by the person required to keep such records or documents, as the Secretary may by regulations prescribe, and shall be kept available for inspection by any internal revenue officer during business hours.",
    "The Secretary may enter during business hours the premises (including places of storage) of any dealer for the purpose of inspecting or examining any records or other documents required to be kept by such dealer under this chapter or regulations issued pursuant thereto and any distilled spirits, wines, or beer kept or stored by such dealer on such premises."]
  -- US:5131
  | .industrialPackage =>
    ["The Secretary may, at his discretion and under such regulations as he may prescribe, authorize a dealer (as defined in section 5121(c)) engaging in the business of supplying distilled spirits for industrial uses to package distilled spirits, on which the tax has been paid or determined, for such uses in containers of a capacity in excess of 1 wine gallon and not more than 5 wine gallons.",
    "For provisions relating to containers of distilled spirits, see section 5206."]
  -- US:5132
  | .sourceRestriction =>
    ["Except as provided in regulations prescribed by the Secretary, it shall be unlawful for a dealer to purchase distilled spirits for resale from any person other than a wholesale dealer in liquors who is required to keep the records prescribed by section 5121.",
    "A limited retail dealer may lawfully purchase distilled spirits for resale from a retail dealer in liquors.",
    "For penalty and forfeiture provisions applicable to violations of subsection (a), see sections 5687 and 7302."]
  -- US:5206
  | .containerMark =>
    ["The Secretary shall by regulations prescribe the types or kinds of containers which may be used to contain, store, transfer, convey, remove, or withdraw distilled spirits.",
    "The Secretary may by regulations prescribe the standards of fill for approved containers.",
    "Containers of distilled spirits (and cases containing bottles or other containers of such spirits) shall be marked, branded, or identified in such manner as the Secretary shall by regulations prescribe.",
    "Every person who empties, or causes to be emptied, any container of distilled spirits bearing any mark or brand required by law (or regulations pursuant thereto) shall at the time of emptying such container efface and obliterate such mark or brand; except that the Secretary may, by regulations, waive any requirement of this subsection where he determines that no jeopardy to the revenue will be involved.",
    "This section shall be applicable exclusively with respect to containers of distilled spirits for industrial use, with respect to containers of distilled spirits of a capacity of more than one gallon for other than industrial use, and with respect to cases containing bottles or other containers of distilled spirits.",
    "For other provisions relating to regulation of containers of distilled spirits, see section 5301.",
    "For provisions relating to labeling containers of distilled spirits of one gallon or less for nonindustrial uses, see section 105(e) of the Federal Alcohol Administration Act ( 27 U.S.C. 205(e) ).",
    "For provisions relating to the marking and branding of containers of distilled spirits by proprietors, see section 5204(c).",
    "For penalties and forfeitures relating to marks and brands, see sections 5604 and 5613."]
  -- US:5301
  | .saleContainer =>
    ["Whenever in his judgment such action is necessary to protect the revenue, the Secretary is authorized, by the regulations prescribed by him and permits issued thereunder if required by him—",
    "to regulate the kind, size, branding, marking, sale, resale, possession, use, and reuse of containers (of a capacity of not more than 5 wine gallons) designed or intended for use for the sale of distilled spirits (within the meaning of such term as it is used in section 5002(a)(8) for other than industrial use; and",
    "to require, of persons manufacturing, dealing in, or using any such containers, the submission to such inspection, the keeping of such records, and the filing of such reports as may be deemed by him reasonably necessary in connection therewith.",
    "Any requirements imposed under this section shall be in addition to any other requirements imposed by, or pursuant to, law and shall apply as well to persons not liable for tax under the internal revenue laws as to persons so liable.",
    "Every person disposing of containers of the character used for the packaging of distilled spirits shall, when required by the Secretary for protection of the revenue, render a correct return, in such form and manner as the Secretary may by regulations prescribe, showing the name and address of the person to whom each disposition was made, with such details as to the quantities so disposed of or other information which the Secretary may require as to each such disposition. Every person required to render a return under this section shall keep such records as will enable such person to render a correct return. Such records shall be preserved for such period as the Secretary shall by regulations prescribe, and shall be kept available for inspection by any internal revenue officer during business hours.",
    "No person who sells, or offers for sale, distilled spirits, or agent or employee of such person, shall—",
    "place in any liquor bottle any distilled spirits whatsoever other than those contained in such bottle at the time of tax determination under the provisions of this chapter; or",
    "possess any liquor bottle in which any distilled spirits have been placed in violation of the provisions of paragraph (1); or",
    "by the addition of any substance whatsoever to any liquor bottle, in any manner alter or increase any portion of the original contents contained in such bottle at the time of tax determination under the provisions of this chapter; or",
    "possess any liquor bottle, any portion of the contents of which has been altered or increased in violation of the provisions of paragraph (3);",
    "except that the Secretary may by regulations authorize the reuse of liquor bottles, under such conditions as he may by regulations prescribe. When used in this subsection the term “liquor bottle” shall mean a liquor bottle or other container which has been used for the bottling or packaging of distilled spirits under regulations issued pursuant to subsection (a).",
    "The immediate container of distilled spirits withdrawn from bonded premises, or from customs custody, on determination of tax shall bear a closure or other device which is designed so as to require breaking in order to gain access to the contents of such container. The preceding sentence shall not apply to containers of bulk distilled spirits.",
    "For penalty for violation of this section, see section 5606."]
  -- US:5201
  | .regulatedOperation =>
    ["Proprietors of distilled spirits plants shall conduct all operations authorized to be conducted on the premises of such plants under such regulations as the Secretary shall prescribe.",
    "The regulations of the Secretary under this chapter respecting the production, warehousing, denaturing, distribution, sale, export, and use of distilled spirits for industrial purposes shall be such as he deems necessary, advisable, or proper to secure the revenue, to prevent diversion to illegal uses, and to place the distilled spirits industry and other industries using such distilled spirits as a chemical raw material or for other lawful industrial purposes on the highest possible plane of scientific and commercial efficiency and development consistent with the provisions of this chapter. Where nonpotable chemical mixtures containing distilled spirits are produced for transfer to the bonded premises of a distilled spirits plant for completion of processing, the Secretary may waive any provision of this chapter with respect to the production of such mixtures, and the processing of such mixtures on the bonded premises shall be deemed to be production of distilled spirits for purposes of this chapter.",
    "The Secretary may prescribe regulations relating to hours for distillery operations and to hours for removal of distilled spirits from distilled spirits plants; however, such regulations shall not be more restrictive, as to any operation or function, that the provisions of internal revenue law and regulations relating to such operation or function in effect on the day preceding the effective date of this section.",
    "The Secretary may provide by regulations for the addition of tracer elements to distilled spirits to facilitate the enforcement of this chapter. Tracer elements to be added to distilled spirits at any distilled spirits plant under provisions of this subsection shall be of such character and in such quantity as the Secretary may authorize or require, and such as will not impair the quality of the distilled spirits for their intended use."]
  -- US:5203
  | .officerAccess =>
    ["Every proprietor of a distilled spirits plant shall furnish the Secretary such keys as may be required for internal revenue officers to gain access to the premises and any structures thereon, and such premises shall always be kept accessible to any officer having such keys.",
    "It shall be lawful for any internal revenue officer at all times, as well by night as by day, to enter any distilled spirits plant, or any other premises where distilled spirits operations are carried on, or structure or place used in connection therewith for storage or other purposes; to make examination of the materials, equipment, and facilities thereon; and make such gauges and inventories as he deems necessary. Whenever any officer, having demanded admittance, and having declared his name and office, is not admitted into such premises by the proprietor or other person having charge thereof, it shall be lawful for such officer, at all times, as well by night as by day, to use such force as is necessary for him to gain entry to such premises.",
    "On the demand of any internal revenue officer or agent, every proprietor of a distilled spirits plant shall furnish the necessary facilities and assistance to enable the officer or agent to gauge the spirits in any container or to examine any apparatus, equipment, containers, or materials on such premises. Such proprietor shall also, on demand of such officer or agent, open all doors, and open for examination all boxes, packages, and all casks, barrels, and other vessels on such premises.",
    "It shall be lawful for any internal revenue officer, and any person acting in his aid, to break up the ground on any part of a distilled spirits plant or any other premises where distilled spirits operations are carried on, or any ground adjoining or near to such plant or premises, or any wall or partition thereof, or belonging thereto, or other place, to search for any pipe, cock, private conveyance, or utensil; and, upon finding any such pipe or conveyance leading therefrom or thereto, to break up any ground, house, wall, or other place through or into which such pipe or other conveyance leads, and to break or cut away such pipe or other conveyance, and turn any cock, or to examine whether such pipe or other conveyance conveys or conceals any distilled spirits, mash, wort, or beer, or other liquor, from the sight or view of the officer, so as to prevent or hinder him from taking a true account thereof.",
    "For penalty for violation of this section, see section 5687."]
  -- US:5204
  | .officialMeasurement =>
    ["The Secretary may by regulations require the gauging of distilled spirits for such purposes, as he may deem necessary, and all required gauges shall be made at such times and under such conditions as he may by regulations prescribe.",
    "For the determination of tax and the pre­vention and detection of frauds, the Secretary may prescribe for use such hydrometers, saccharometers, weighing and gauging instruments, or other means or methods for ascertaining the quantity, gravity, and producing capacity of any mash, wort, or beer used, or to be used, in the production of distilled spirits, and the strength and quantity of spirits subject to tax, as he may deem necessary; and he may prescribe regulations to secure a uniform and correct system of inspection, weighing, marking, and gauging of spirits.",
    "The Secretary may by regulations require the proprietor of a distilled spirits plant, at the proprietor’s expense and under such supervision as the Secretary may require, to do such gauging, marking, and branding and such mechanical labor pertaining thereto as the Secretary deems proper and determines may be done without danger to the revenue."]
  -- US:5207
  | .spiritRecords =>
    ["Every distilled spirits plant proprietor shall keep records in such form and manner as the Secretary shall by regulations prescribe of:",
    "The following production activities—",
    "the receipt of materials intended for use in the production of distilled spirits, and the use thereof,",
    "the receipt and use of distilled spirits received for redistillation, and",
    "the kind and quantity of distilled spirits produced.",
    "The following storage activities—",
    "the kind and quantity of distilled spirits, wines, and alcoholic ingredients entered into storage,",
    "the kind and quantity of distilled spirits, wines, and alcoholic ingredients removed, and the purpose for which removed, and",
    "the kind and quantity of distilled spirits returned to storage.",
    "The following denaturation activities—",
    "the kind and quantity of denaturants received and used or otherwise disposed of,",
    "the kind and quantity of distilled spirits denatured, and",
    "the kind and quantity of denatured distilled spirits removed.",
    "The following processing activities—",
    "all distilled spirits, wines, and alcoholic ingredients received or transferred,",
    "the kind and quantity of distilled spirits packaged or bottled, and",
    "the kind and quantity of distilled spirits removed from his premises.",
    "Such additional information with respect to activities described in paragraphs (1), (2), (3), and (4), and with respect to other activities, as may by regulations be required.",
    "Every person required to keep records under subsection (a) shall render such reports covering his operations, at such times and in such form and manner and containing such information, as the Secretary shall by regulations prescribe.",
    "The records required by subsection (a) and a copy of each report required by subsection (b) shall be available for inspection by any internal revenue officer during business hours, and shall be preserved by the person required to keep such records and reports for such period as the Secretary shall by regulations prescribe.",
    "For penalty and forfeiture for refusal or neglect to keep records required under this section, or for false entries therein, see sections 5603 and 5615(5)."]
  -- US:5211
  | .productionEntry =>
    ["Distilled spirits in the process of production in a distilled spirits plant may be held prior to the production gauge only for so long as is reasonably necessary to complete the process of production. Under such regulations as the Secretary shall prescribe, all distilled spirits produced in a distilled spirits plant shall be gauged and a record made of such gauge within a reasonable time after the production thereof has been completed. The proprietor shall, pursuant to such production gauge and in accordance with such regulations as the Secretary shall prescribe, make appropriate entry for—",
    "deposit of such spirits on bonded premises for storage or processing;",
    "withdrawal upon determination of tax as authorized by law;",
    "withdrawal under the provisions of section 5214; and",
    "transfer for redistillation under the provisions of section 5223."]
  -- US:5221
  | .operatingNotice =>
    ["The proprietor of a distilled spirits plant authorized to produce distilled spirits shall not commence production operations until written notice has been given to the Secretary stating when operations will begin. Any proprietor of a distilled spirits plant desiring to suspend production of distilled spirits shall give notice in writing to the Secretary, stating when he will suspend such operations. Pursuant to such notice, an internal revenue officer shall take such action as the Secretary shall prescribe to prevent the production of distilled spirits. No proprietor, after having given such notice, shall, after the time stated therein, produce distilled spirits on such premises until he again gives notice in writing to the Secretary stating the time when he will resume operations. At the time stated in the notice of resuming such operations an internal revenue officer shall take such action as is necessary to permit operations to be resumed. The notices submitted under this section shall be in such form and submitted in such manner as the Secretary may by regulations require. Nothing in this section shall apply to suspensions caused by unavoidable accidents; and the Secretary shall prescribe regulations to govern such cases of involuntary suspension.",
    "For penalty and forfeiture for carrying on the business of distiller after having given notice of suspension, see sections 5601(a)(14) and 5615(3)."]
  -- US:5222
  | .materialAuthority =>
    ["No mash, wort, or wash fit for distillation or for the production of distilled spirits shall be made or fermented in any building or on any premises other than on the bonded premises of a distilled spirits plant duly authorized to produce distilled spirits according to law; and no mash, wort, or wash so made or fermented shall be removed from any such premises before being distilled, except as authorized by the Secretary; and no person other than an authorized distiller shall, by distillation or any other process, produce distilled spirits from any mash, wort, wash, or other material.",
    "Nothing in this subsection shall be construed to apply to—",
    "authorized operations performed on the premises of vinegar plants established under part I of subchapter H;",
    "authorized production and removal of fermented materials produced on authorized brewery or bonded wine cellar premises as provided by law;",
    "products exempt from tax under the provisions of section 5042 or 5053(e); or",
    "fermented materials used in the manufacture of vinegar by fermentation.",
    "Under such regulations as the Secretary may prescribe, fermented materials to be used in the production of distilled spirits may be received on the bonded premises of a distilled spirits plant authorized to produce distilled spirits as follows—",
    "from the premises of a bonded wine cellar authorized to remove such material by section 5362(c)(6);",
    "beer conveyed without payment of tax from brewery premises, beer which has been lawfully removed from brewery premises upon determination of tax, or",
    "cider exempt from tax under the provisions of section 5042(a)(1).",
    "The Secretary may by regulations provide for the removal from the distilling system, and the addition to the fermented or unfermented distilling material, of distilled spirits containing substantial quantities of fusel oil or aldehydes, or other extraneous substances.",
    "For penalty and forfeiture for unlawful production, removal, or use of material fit for distillation or for the production of distilled spirits, and for penalty and forfeiture for unlawful production of distilled spirits, see sections 5601(a)(7), 5601(a)(8), and 5615(4)."]
  -- US:5244
  | .industrialReferences =>
    ["For provisions authorizing the withdrawal from the bonded premises of a distilled spirits plant of denatured distilled spirits, see section 5214(a)(1).",
    "For provisions requiring a permit to procure specially denatured distilled spirits, see section 5271."]
  -- US:5368
  | .cellarIdentification =>
    ["All wine or wine spirits shall be locked, sealed, and gauged, and shall be marked, branded, labeled, or otherwise identified, in such manner as the Secretary may by regulations prescribe.",
    "Wines shall be removed in such containers (including vessels, vehicles, and pipelines) bearing such marks and labels evidencing compliance with this chapter, as the Secretary may by regulations prescribe."]
  -- US:5415
  | .breweryRecords =>
    ["Every brewer shall keep records, in such form and containing such information as the Secretary shall prescribe by regulations as necessary for protection of the revenue. These records shall be preserved by the person required to keep such records for such period as the Secretary shall by regulations prescribe, and shall be available during business hours for examination and taking of abstracts therefrom by any internal revenue officer.",
    "Every brewer shall make true and accurate returns of his operations and transactions in the form, at the times, and for such periods as the Secretary shall by regulation prescribe."]
  -- US:5553
  | .assignedRevenue =>
    ["The Secretary is authorized to assign to any premises established under the provisions of this chapter such number of internal revenue officers as may be deemed necessary.",
    "When used in this chapter, the term “internal revenue officer assigned to the premises” means the internal revenue officer assigned by the Secretary to duties at premises established and operated under the provisions of this chapter."]
  -- US:5555
  | .chapterRecords =>
    ["Every person liable to any tax imposed by this chapter, or for the collection thereof, shall keep such records, render such statements, make such returns, and comply with such rules and regulations as the Secretary may prescribe. The Secretary shall permit a person to employ a unified system for any records, statements, and returns required to be kept, rendered, or made under this section for any beer produced in the brewery for which the tax imposed by section 5051 has been determined, including any beer which has been removed for consumption on the premises of the brewery.",
    "Whenever in this chapter any record is required to be made or kept, or statement or return is required to be made by any person, the Secretary may by regulation waive, in whole or in part, such requirement when he deems such requirement to no longer serve a necessary purpose. This subsection shall not be construed as authorizing the waiver of the payment of any tax.",
    "Whenever in this chapter any record is required to be made and preserved by any person, the Secretary may by regulations authorize such person to record, copy, or reproduce by any photographic, photostatic, microfilm, microcard, miniature photographic, or other process, which accurately reproduces or forms a durable medium for so reproducing the original of such record and to retain such reproduction in lieu of the original. Every person who is authorized to retain such reproduction in lieu of the original shall, under such regulations as the Secretary may prescribe, preserve such reproduction in conveniently accessible files and make provision for examining, viewing, and using such reproduction the same as if it were the original. Such reproduction shall be treated and considered for all purposes as though it were the original record and all provisions of law applicable to the original shall be applicable to such reproduction. Such reproduction, or enlargement or facsimile thereof, shall be admissible in evidence in the same manner and under the same conditions as provided for the admission of reproductions, enlargements, or facsimiles of records made in the regular course of business under section 1732(b) of title 28 of the United States Code."]
  -- US:5557
  | .revenueProsecution =>
    ["The Secretary shall investigate violations of this subtitle and in any case in which prosecution appears warranted the Secretary shall report the violation to the United States Attorney for the district in which such violation was committed, who is hereby charged with the duty of prosecuting the offenders, subject to the direction of the Attorney General, as in the case of other offenses against the laws of the United States; and the Secretary may swear out warrants before United States magistrate judges or other officers or courts authorized to issue warrants for the apprehension of such offenders, and may, subject to the control of such United States Attorney, conduct the prosecution at the committing trial for the purpose of having the offenders held for the action of a grand jury. Section 3041 of title 18 of the United States Code is hereby made applicable in the enforcement of this subtitle.",
    "For provisions relating to the issuance of search warrants, see the Federal Rules of Criminal Procedure."]
  -- US:5271
  | .userLicensing =>
    ["No person shall—",
    "procure or use distilled spirits free of tax under the provisions of section 5214(a)(2) or (3); or",
    "procure, deal in, or use specially denatured distilled spirits; or",
    "recover specially or completely denatured distilled spirits, until he has filed an application with and received a permit to do so from the Secretary.",
    "The application required by subsection (a) shall be in such form, shall be submitted at such times, and shall contain such information, as the Secretary shall by regulations prescribe.",
    "Permits under this section shall, under such regulations as the Secretary shall prescribe, designate and limit the acts which are permitted, and the place where and time when such acts may be performed. Such permits shall be issued in such form and under such conditions as the Secretary may by regulations prescribe.",
    "Any application submitted under this section may be disapproved and the permit denied if the Secretary, after notice and opportunity for hearing, finds that—",
    "in case of an application to withdraw and use distilled spirits free of tax, the applicant is not authorized by law or regulations issued pursuant thereto to withdraw or use such distilled spirits; or",
    "the applicant (including, in the case of a corporation, any officer, director, or principal stockholder, and, in the case of a partnership, a partner) is, by reason of his business experience, financial standing, or trade connections, not likely to maintain operations in compliance with this chapter; or",
    "the applicant has failed to disclose any material information required, or made any false statement as to any material fact, in connection with his application; or",
    "the premises on which it is proposed to conduct the business are not adequate to protect the revenue.",
    "With respect to any change relating to the information contained in the application for a permit issued under this section, the Secretary may by regulations require the filing of written notice of such change and, where the change affects the terms of the permit, require the filing of an amended application.",
    "If, after notice and hearing, the Secretary finds that any person holding a permit issued under this section—",
    "has not in good faith complied with the provisions of this chapter or regulations issued thereunder; or",
    "has violated the conditions of such permit; or",
    "has made any false statement as to any material fact in his application therefor; or",
    "has failed to disclose any material information required to be furnished; or",
    "has violated or conspired to violate any law of the United States relating to intoxicating liquor, or has been convicted of any offense under this title punishable as a felony or of any conspiracy to commit such offense; or",
    "is, in the case of any person who has a permit under subsection (a)(1) or (a)(2), by reason of his operations, no longer warranted in procuring or using the distilled spirits or specially denatured distilled spirits authorized by his permit; or",
    "has, in the case of any person who has a permit under subsection (a)(2), manufactured articles which do not correspond to the descriptions and limitations prescribed by law and regulations; or",
    "has not engaged in any of the operations authorized by the permit for a period of more than 2 years;",
    "such permit may, in whole or in part, be revoked or be suspended for such period as the Secretary deems proper.",
    "Permits issued under this section, unless terminated by the terms of the permit, shall continue in effect until suspended or revoked as provided in this section, or until voluntarily surrendered.",
    "Permits issued under this section, to use distilled spirits free of tax, to deal in, or use specially denatured distilled spirits, or to recover specially or completely denatured distilled spirits, shall be kept posted available for inspection on the premises covered by the permit.",
    "The Secretary shall prescribe all necessary regulations relating to issuance, denial, suspension, or revocation, of permits under this section, and for the disposition of distilled spirits (including specially denatured distilled spirits) procured under permit pursuant to this section which remain unused when such permit is no longer in effect."]
  -- US:5272
  | .useSecurity =>
    ["Before any permit required by section 5271(a) is granted, the Secretary may require a bond, in such form and amount as he may prescribe, to insure compliance with the terms of the permit and the provisions of this chapter.",
    "No bond shall be required in the case of permits issued to the United States or any governmental agency thereof, or to the several States or any political subdivision thereof, or to the District of Columbia."]
  -- US:5273
  | .authorizedArticles =>
    ["Any person using specially denatured distilled spirits in the manufacture of articles shall file such formulas and statements of process, submit such samples, and comply with such other requirements, as the Secretary shall by regulations prescribe, and no person shall use specially denatured distilled spirits in the manufacture or production of any article until approval of the article, formula, and process has been obtained from the Secretary.",
    "No person shall use denatured distilled spirits in the manufacture of medicinal preparations or flavoring extracts for internal human use where any of the spirits remains in the finished product.",
    "No person shall sell or offer for sale for internal human use any medicinal preparations or flavoring extracts manufactured from denatured distilled spirits where any of the spirits remains in the finished product.",
    "Manufacturers employing processes in which denatured distilled spirits withdrawn under section 5214(a)(1) are expressed, evaporated, or otherwise removed, from the articles manufactured shall be permitted to recover such distilled spirits and to have such distilled spirits restored to a condition suitable solely for reuse in manufacturing processes under such regulations as the Secretary may prescribe.",
    "No person shall withdraw or sell denatured distilled spirits, or sell any article containing denatured distilled spirits for beverage purposes.",
    "For penalty and forfeiture for unlawful use or concealment of denatured distilled spirits, see section 5607.",
    "For applicability of all provisions of law relating to distilled spirits that are not denatured, including those requiring payment of tax, to denatured distilled spirits or articles produced, withdrawn, sold, transported, or used in violation of law or regulations, see section 5001(a)(5).",
    "For definition of “articles”, see section 5002(a)(14)."]
  -- US:5291
  | .dispositionReports =>
    ["Every person disposing of any substance of the character used in the manufacture of distilled spirits, or disposing of denatured distilled spirits or articles from which distilled spirits may be recovered, shall, when required by the Secretary, render a correct return, in such form and manner as the Secretary may by regulations prescribe, showing the name and address of the person to whom each disposition was made, with such details, as to the quantity so disposed of or other information which the Secretary may require as to each such disposition, as will enable the Secretary to determine whether all taxes due with respect to any distilled spirits manufactured or recovered from any such substance, denatured, distilled spirits, or articles, have been paid. Every person required to render a return under this section shall keep such records as will enable such person to render a correct return. Such records shall be preserved for such period as the Secretary shall by regulations prescribe, and shall be kept available for inspection by any internal revenue officer during business hours.",
    "For the definition of distilled spirits, see section 5002(a)(8).",
    "For the definition of articles, see section 5002(a)(14).",
    "For penalty for violation of subsection (a), see section 5605."]
  -- US:5312
  | .institutionExperiment =>
    ["Under such regulations as the Secretary may prescribe and on the filing of such bonds and applications as he may require, any scientific university, college of learning, or institution of scientific research may produce, receive, blend, treat, test, and store distilled spirits, without payment of tax, for experimental or research use but not for consumption (other than organoleptic tests) or sale, in such quantities as may be reasonably necessary for such purposes.",
    "Under such regulations as the Secretary may prescribe and on the filing of such bonds and applications as he may require, experimental distilled spirits plants may, at the discretion of the Secretary, be established and operated for specific and limited periods of time solely for experimentation in, or development of—",
    "sources of materials from which distilled spirits may be produced;",
    "processes by which distilled spirits may be produced or refined; or",
    "industrial uses of distilled spirits.",
    "The Secretary may by regulations provide for the waiver of any provision of this chapter (other than this section) to the extent he deems necessary to effectuate the purposes of this section, except that he may not waive the payment of any tax on distilled spirits removed from any such university, college, institution, or plant."]
  -- US:5314
  | .territoryAlcohol =>
    ["The provisions of this subsection shall not apply to the Commonwealth of Puerto Rico unless the Legislative Assembly of the Commonwealth of Puerto Rico expressly consents thereto in the manner prescribed in the constitution of the Commonwealth of Puerto Rico, for the enactment of a law.",
    "Distilled spirits for the purposes authorized in section 5214(a)(2) and (3), denatured distilled spirits, and articles, as described in this paragraph, produced or manufactured in Puerto Rico, may be brought into the United States free of any tax imposed by section 5001(a)(9) or 7652(a)(1) for disposal under the same conditions as like spirits, denatured spirits, and articles, produced or manufactured in the United States; and the provisions of this chapter and regulations promulgated thereunder (and all other provisions of the internal revenue laws applicable to the enforcement thereof, including the penalties of special application thereto) relating to the production, bonded warehousing, and denaturation of distilled spirits, to the withdrawal of distilled spirits or denatured distilled spirits, and to the manufacture of articles from denatured distilled spirits, shall, insofar as applicable, extend to and apply in Puerto Rico in respect of—",
    "distilled spirits for shipment to the United States for the purposes authorized in section 5214(a)(2) and (3);",
    "distilled spirits for denaturation;",
    "denatured distilled spirits for shipment to the United States;",
    "denatured distilled spirits for use in the manufacture of articles for shipment to the United States; and",
    "articles, manufactured from denatured distilled spirits, for shipment to the United States.",
    "Distilled spirits (including denatured distilled spirits) may be withdrawn from the bonded premises of a distilled spirits plant in Puerto Rico pursuant to authorization issued under the laws of the Commonwealth of Puerto Rico; such spirits so withdrawn, and products containing such spirits so withdrawn, may not be brought into the United States free of tax.",
    "Any expenses incurred by the Treasury Department in connection with the enforcement in Puerto Rico of the provisions of this subtitle and section 7652(a), and regulations promulgated thereunder, shall be charged against and retained out of taxes collected under this title in respect of commodities of Puerto Rican manufacture brought into the United States. The funds so retained shall be deposited as a reimbursement to the appropriation to which such expenses were originally charged.",
    "Distilled spirits for the purposes authorized in section 5214(a)(2) and (3), denatured distilled spirits, and articles, as described in this paragraph, produced or manufactured in the Virgin Islands, may be brought into the United States free of any tax imposed by section 7652(b)(1) for disposal under the same conditions as like spirits, denatured spirits, and articles, produced or manufactured in the United States; and the provisions of this chapter and regulations promulgated thereunder (and all other provisions of the internal revenue laws applicable to the enforcement thereof, including the penalties of special application thereto) relating to the production, bonded warehousing, and denaturation of distilled spirits, to the withdrawal of distilled spirits or denatured distilled spirits, and to the manufacture of articles from denatured distilled spirits, shall, insofar as applicable, extend to and apply in the Virgin Islands in respect of—",
    "distilled spirits for shipment to the United States for the purposes authorized in section 5214(a)(2) and (3);",
    "distilled spirits for denaturation;",
    "denatured distilled spirits for shipment to the United States;",
    "denatured distilled spirits for use in the manufacture of articles for shipment to the United States; and",
    "articles, manufactured from denatured distilled spirits, for shipment to the United States.",
    "The insular government of the Virgin Islands shall advance to the Treasury of the United States such funds as may be required from time to time by the Secretary for the purpose of defraying all expenses incurred by the Treasury Department in connection with the enforcement in the Virgin Islands of paragraph (1) and regulations promulgated thereunder. The funds so advanced shall be deposited in a separate trust fund in the Treasury of the United States and shall be available to the Treasury Department for the purposes of this subsection.",
    "The Secretary may authorize the Governor of the Virgin Islands, or his duly authorized agents, to issue or adopt such regulations, to approve such bonds, and to issue, suspend, or revoke such permits, as are necessary to carry out the provisions of this subsection. When regulations have been issued or adopted under this paragraph with concurrence of the Secretary he may exempt the Virgin Islands from any provisions of law and regulations otherwise made applicable by the provisions of paragraph (1), except that denatured distilled spirits, articles and distilled spirits for tax-free purposes which are brought into the United States from the Virgin Islands under the provisions of this subsection shall in all respects conform to the requirements of law and regulations imposed on like products of domestic manufacture."]
  -- US:5502
  | .vinegarRegistration =>
    ["Every person, before commencing the business of manufacturing vinegar by the vaporizing process, and at such other times as the Secretary may by regulations prescribe, shall make application to the Secretary for the registration of his plant and receive permission to operate. No application required under this section shall be approved until the applicant has complied with all requirements of law, and regulations prescribed by the Secretary, in relation to such business. With respect to any change in such business after approval of an application, the Secretary may by regulations authorize the filing of written notice of such change or require the filing of an application to make such change.",
    "The application required by subsection (a) shall be in such form and contain such information as the Secretary shall by regulations prescribe to enable him to determine the identity of the applicant, the location and extent of the premises, the type of operations to be conducted on such premises, and whether the operations will be in conformity with law and regulations."]
  -- US:5504
  | .vinegarOperation =>
    ["Any manufacturer of vinegar qualified under this part may, under such regulations as the Secretary shall prescribe, separate by a vaporizing process the distilled spirits from the mash produced by him, and condense the vapor by introducing it into the water or other liquid used in making vinegar in his plant.",
    "No person shall remove, or cause to be removed, from any plant established under this part any vinegar or other fluid or material containing a greater proportion than 2 percent of proof spirits.",
    "Every person manufacturing vinegar by the vaporizing process shall keep such records and file such reports as the Secretary shall by regulations prescribe of the kind and quantity of materials received on his premises and fermented or mashed, the quantity of low wines produced, the quantity of such low wines used in the manufacture of vinegar, the quantity of vinegar produced, the quantity of vinegar removed from the premises, and such other information as may by regulations be required. Such records, and a copy of such reports, shall be preserved as regulations shall prescribe, and shall be kept available for inspection by any internal revenue officer during business hours."]
  -- US:5505
  | .vinegarTax =>
    ["The taxes imposed by subchapter A shall be applicable to any distilled spirits produced in violation of section 5501 or removed in violation of section 5504(b).",
    "Plants established under this part shall not be located on any premises where distilling is prohibited under section 5601(a)(6).",
    "The provisions of section 5203(b), (c), and (d), relating to right of entry and examination, furnishing facilities and assistance, and authority to break up grounds or walls, shall be applicable to all premises established under this part, and to all proprietors thereof, and their workmen or other persons employed by them.",
    "Stills on the premises of plants established under this part shall be registered as provided in section 5179.",
    "The provisions of section 5552 relating to the installation of meters, tanks, and other apparatus shall be applicable to plants established under this part.",
    "The provisions of section 5553(a) relating to the assignment of internal revenue officers shall be applicable to plants established under this part.",
    "The provisions of section 5555(b) relating to the authority of the Secretary to waive records, statements, and returns shall be applicable to records, statements, or returns required by this part.",
    "The provisions of section 5556 relating to the prescribing of regulations shall be applicable to this part.",
    "The penalties and forfeitures provided in sections 5601(a)(1), (6), and (12), 5603, 5615(1) and (4), 5686, and 5687 shall be applicable to this part.",
    "This chapter (other than this part and the provisions referred to in subsection (a), (b), (c), (d), (e), (f), (g), (h), (i) shall not be applicable with respect to plants established or operations conducted under this part."]
  -- US:5511
  | .fruitException =>
    ["This chapter (other than sections 5178(a)(2)(C), 5179, 5203(b), (c), and (d), and 5552) shall not be applicable with respect to the manufacture, by any process which includes evaporations from the mash or juice of any fruit, of any volatile fruit-flavor concentrate if—",
    "such concentrate, and the mash or juice from which it is produced, contains no more alcohol than is reasonably unavoidable in the manufacture of such concentrate; and",
    "such concentrate is rendered unfit for use as a beverage before removal from the place of manufacture, or (in the case of a concentrate which does not exceed 24 percent alcohol by volume) such concentrate is transferred to a bonded wine cellar for use in production of natural wine as provided in section 5382; and",
    "the manufacturer thereof makes such application, keeps such records, renders such reports, files such bonds, and complies with such other requirements with respect to the production, removal, sale, transportation, and use of such concentrate and of the mash or juice from which such concentrate is produced, as the Secretary may by regulations prescribe as necessary for the protection of the revenue."]
end TaxLaw.BusinessCreditsTransactionSurtaxLaw
