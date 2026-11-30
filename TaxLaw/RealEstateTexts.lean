import TaxLaw.BrokersAndIssuers
namespace TaxLaw.RealEstateLaw
open Lean
-- Compare complete normalized bodies. Only the listed questions have semantics here.
inductive Code where
  | nextLien
  | unchangedPart
  | errorInBase
  | overridingMethod
  | replaceVines
  | readingDivision
  | twice
  | property
  | realEstate
  | improvement
  | solarInactive
  | movable
  | conditionalPersonal
  | valueStandards
  | interestRights
  | propertyPlat
  | board
  | taxAgency
  | revenueRegion
  | assessor
  | entryControls
  | lienDate
  | assessmentYear
  | stateAppraiser
  | securedRoll
  | machineRoll
  | noPaper
  | unsecured
  | includedChange
  | redeemCertificate
  | establishJoint
  | employeePlan
  | buyProperty
  | smallerPortion
  | otherTenantDied
  | realEstateStatement
  | firstHalf
  | control
  | flipOne
  | buyerNotifies
  | entityNotifies
  | countyStatement
  | preliminary
  | uniformReport
  | leaseOfExempt
  | governmental
  | insuranceTransfer
  | unrecordedUnits
  | notPublic
  | askDirectly
  | informationMissing
  | approvedLife
  | statementPenalty
  | successorPenalty
  | appealPenalty
  | residentPark
  | sequenceOfSales
  | residentMarina
  | nonresidence
  | originalSale
  | condemnation
  | definitionOfWork
  | catastrophe
  | plans
  | installedSolar
  | fireProtection
  | dwellingAccess
  | strengthen
  | access
  | catchRain
  | onlyThisChapter
  | additional
  | presentRoll
  | followingRoll
  | currentLevy
  | publicLeaseValue
  | fiscal
  | additionalRoll
  | eventValue
  | oldTaxableValue
  | newAppraisal
  | deemedComplete
  | notAnEscape
  | articleXIIIA
  | separateFixtures
  | beforeAnyChange
  | addedExemption
  | localEligibility
  | charityDeadline
  | netEnrollment
  | supplementDue
  | collectionCost
  | smallOrdinance
  | valuationNotice
  | missedMail
  | toAuditor
  | registerCharge
  | negativePay
  | collectorCharged
  | sendDisclosures
  | afterFive
  | secondCost
  | lienDefault
  | julyDefault
  | splitLevy
  | reserveFive
  | initialRollGrant
  | initialOnly
  | schoolShares
  | directDistrict
  | lateProceeds
  | commencement
  | originalOrLater
  | modernBase
  | unfinishedAppeal
  | newOwnerMustReport
  | deemedValid
  | fiveYearsFromSale
  | foreignClosing
  | closingChoice
  | unnotified
  | withholdingLiability
  | incomeAndCredit
  | taxAlreadyPaid
  | refundPayee
  | nonresidentCredit
  | withheldForYear
  | eciLandGain
  | foreignIncomeSale
  | capitalizedUnit
  | intangibles
  | unsalableStock
  | inventoryLevy
  | growersStock
  | documentedVessel
  | taxDebt
  | isCurrentLevy
  | rollByLien
  | taxSold
  | assessAtLien
  | possessionAndSecurity
  | militaryUnit
  | contractWarning
  | leaseToOwner
  | publicTenancy
  | oldGround
  | oilBefore
  | oilLater
  | videoAccess
  | airportTermCap
  | boardActs
  | controllerActs
  | countyMinimal
  | postmarkWithin
  | burdenOnProof
  | collectorFacsimile
  | digitalBOE
  | alternateClerk
  | abbreviate
  | saleAuthority
  | titleCollector
  | photoFee
  | paidCertificate
  | taxAgencyRecording
  | bondLienReport
  | noncountyTitle
  | sharedAudit
  | uniformAppraisal
  | stormCounty
  | stormSecond
  | quakeProperty
  | quakeFirst
  | quakeSupplement
  | temporaryPause
  | oldDelinquent
  | reportSupplement86
  | averageDelinquency
  | certifiedAmount86
  | stormRemit
  | stormExtra
  | stormAudit
  | stormReview
  | notifyOwners
  | reportFirst89
  | reportSupplement89
  | certifiedAmount89
  | quakeRemit
  | quakeExtra
  | quakeAudit
  | quakeReview
  | usOrConnected
  | eciDeductions
  | nraReturns
  | deemedTrade
  | lastFiscalYear
  | twoFuelRoutes
  | creditForTax
  | alienForeignCredit
  | partnerPayments
  | foreignPartner
  | alienPayee
  | foreignEntity
  | foreignExempt
  | virginLimit
  | corporateNEC
  | cargoGross
  | alienInPossession
  | specifiedIsland
  | puertoDeparture
  | territoryTests
  | virginPayment
  | viTaxRestriction
  | treasuryTransfer
  | islandNoticeFailure
  | mortgageReceipt
  | copyOfMortgage
  | abandonSecurity
  | releaseLoan
  | toAnotherBroker
  | issuerNotification
  deriving DecidableEq,Repr,ToJson,FromJson
def Code.words : Code → List String
  -- CA:50@RTC50.2017801
  | .nextLien =>
    ["For purposes of base year values as determined by Section 110.1, values determined for property which is purchased or changes ownership after the 1975 lien date shall be entered on the roll for the lien date next succeeding the date of the purchase or change in ownership. Values determined after the 1975 lien date for property which is newly constructed shall be entered on the roll for the lien date next succeeding the date of completion of the new construction. The value of new construction in progress on the lien date shall be entered on the roll as of the lien date. However, the value of new construction in progress shall not be a base year value until completion of that construction, as described in Section 71."]
  -- CA:71@RTC71.2017802
  | .unchangedPart =>
    ["The assessor shall determine the new base year value for the portion of any taxable real property which has been newly constructed. The base year value of the remainder of the property assessed, which did not undergo new construction, shall not be changed. New construction in progress on the lien date shall be appraised at its full value on that date and each lien date thereafter until the date of completion, at which time the entire portion of property which is newly constructed shall be reappraised at its full value, and that value shall be the base year value. New construction in progress shall not acquire a base year value on each lien date."]
  -- CA:51.5@RTC51.5.19901262
  | .errorInBase =>
    ["(a) Notwithstanding any other provision of the law, any error or omission in the determination of a base year value pursuant to paragraph (2) of subdivision (a) of Section 110.1, including the failure to establish that base year value, which does not involve the exercise of an assessor’s judgment as to value, shall be corrected in any assessment year in which the error or omission is discovered.",
     "(b) An error or an omission described in subdivision (a) which involves the exercise of an assessor’s judgment as to value may be corrected only if it is placed on the current roll or roll being prepared, or is otherwise corrected, within four years after July 1 of the assessment year for which the base year value was first established.",
     "(c) An error or an omission involving the exercise of an assessor’s judgment as to value shall not include errors or omissions resulting from the taxpayer’s fraud, concealment, misrepresentation, or failure to comply with any provision of law for furnishing information required by Sections 441, 470, 480, 480.1, and 480.2, or from clerical errors.",
     "(d) If a correction authorized by subdivision (a) or (b) reduces the base year value, appropriate cancellations or refunds of tax shall be granted in accordance with this division. If the correction increases the base year value, appropriate escape assessments shall be imposed in accordance with this division.",
     "(e) The existence of a clerical error shall be proved by a preponderance of the evidence, except that if the correction is made more than four years after July 1 of the assessment year for which the base year value was first established the clerical error shall be proved by clear and convincing evidence, including the papers in the assessor’s office. Nothing in this subdivision shall be construed to change the standard of proof applicable to a determination of the value of property.",
     "(f) For purposes of this section:",
     "(1) “Assessment year” means an assessment year as defined in Section 118.",
     "(2) “Clerical errors” means only those defects of a mechanical, mathematical, or clerical nature, not involving judgment as to value, where it can be shown from papers in the assessor’s office or other evidence that the defect resulted in a base year value that was not intended by the assessor at the time it was determined."]
  -- CA:52@RTC52.1979242
  | .overridingMethod =>
    ["(a) Notwithstanding any other provision of this division, property which is enforceably restricted pursuant to Section 8 of Article XIII of the California Constitution shall be valued for property tax purposes pursuant to Article 1.5 (commencing with Section 421) and Article 1.9 (commencing with Section 439) of Chapter 3 of Part 2.",
     "(b) Notwithstanding any other provision of this division, property restricted to timberland use pursuant to subdivision (j) of Section 3 of Article XIII of the California Constitution shall be valued for property tax purposes pursuant to Article 1.7 (commencing with Section 431) of Chapter 3 of Part 2.",
     "(c) Notwithstanding any other provision of this division, property subject to valuation as a golf course pursuant to Section 10 of Article XIII of the California Constitution shall be valued for property tax purposes in accordance with such section.",
     "(d) Notwithstanding the provisions of this division, property subject to valuation pursuant to Section 11 of Article XIII of the California Constitution shall be valued for property tax purposes in accordance with such section."]
  -- CA:53@RTC53.20002721
  | .replaceVines =>
    ["(a) Except as provided in subdivision (b), the initial base year value for fruit and nut trees and grapevines subject to exemption pursuant to subdivision (i) of Section 3 of Article XIII of the California Constitution shall be the full cash value of those properties as of the lien date of their first taxable year.",
     "(b) A county board of supervisors may, after consulting with affected local agencies within the county’s boundaries, provide by ordinance that the initial base year value for replacement grapevines that are planted to replace grapevines less than 15 years of age that were removed solely as a result of phylloxera infestation or Pierce’s Disease, and are planted on the same parcel as the replaced grapevines, as certified in writing by the county agricultural commissioner, shall be the base year value of the removed grapevines factored to the lien date of the first taxable year of the replacement grapevines. The assignment of base year replacement value shall be limited to that portion of the replacement grapevines that are substantially equivalent to the grapevines that were replaced, if the replacement grapevines are planted at a greater density."]
  -- CA:101@RTC101.1939154
  | .readingDivision =>
    ["Unless the context otherwise requires, the general provisions hereinafter set forth govern the construction of this division."]
  -- CA:102@RTC102.1939154
  | .twice =>
    ["Nothing in this division shall be construed to permit double taxation."]
  -- CA:103@RTC103.1939154
  | .property =>
    ["“Property” includes all matters and things, real, personal, and mixed, capable of private ownership."]
  -- CA:104@RTC104.1939154
  | .realEstate =>
    ["“Real estate” or “real property” includes:",
     "(a) The possession of, claim to, ownership of, or right to the possession of land.",
     "(b) All mines, minerals, and quarries in the land, all standing timber whether or not belonging to the owner of the land, and all rights and privileges appertaining thereto.",
     "(c) Improvements."]
  -- CA:105@RTC105.2020583
  | .improvement =>
    ["(a) “Improvements” includes both of the following:",
     "(1) All buildings, structures, fixtures, and fences erected on or affixed to the land.",
     "(2) All fruit, nut-bearing, or ornamental trees and vines, not of natural growth, and not exempt from taxation, except date palms under eight years of age.",
     "(b) This section shall be in effect until the date Chapter 4.5 (commencing with Section 83) of Part 0.5 goes into effect pursuant to subdivision (a) of Section 88, and as of that date is repealed."]
  -- CA:105@RTC105.2020584
  | .solarInactive =>
    ["(a) Except as provided in Section 83.5, “improvements” includes both of the following:",
     "(1) All buildings, structures, fixtures, and fences erected on or affixed to the land.",
     "(2) All fruit, nut-bearing, or ornamental trees and vines, not of natural growth, and not exempt from taxation, except date palms under eight years of age.",
     "(b) This section shall go into effect on the date Chapter 4.5 (commencing with Section 83) goes into effect pursuant to subdivision (a) of Section 88."]
  -- CA:106@RTC106.2020585
  | .movable =>
    ["(a) “Personal property” includes all property except real estate.",
     "(b) This section shall be in effect until the date Chapter 4.5 (commencing with Section 83) of Part 0.5 goes into effect pursuant to subdivision (a) of Section 88, and as of that date is repealed."]
  -- CA:106@RTC106.2020586
  | .conditionalPersonal =>
    ["(a) Except as provided in Section 83.5, “personal property” includes all property except real estate.",
     "(b) This section shall go into effect on the date Chapter 4.5 (commencing with Section 83) of Part 0.5 goes into effect pursuant to subdivision (a) of Section 88."]
  -- CA:110.5@RTC110.5.1978292
  | .valueStandards =>
    ["“Full value” means fair market value, full cash value, or such other value standard as is prescribed by the Constitution or in this code under the authorization of the Constitution."]
  -- CA:115@RTC115.1939154
  | .interestRights =>
    ["“Interest” in any property includes any legal or equitable interest."]
  -- CA:116@RTC116.1939154
  | .propertyPlat =>
    ["“Map” includes plat."]
  -- CA:119@RTC119.1939154
  | .board =>
    ["“County board” means the county board of supervisors when sitting as the county board of equalization."]
  -- CA:121@RTC121.19418
  | .taxAgency =>
    ["“Taxing agency” includes the State, county, and city. “Taxing agency” also includes every district that assesses property for taxation purposes and levies taxes or assessments on the property so assessed."]
  -- CA:122@RTC122.1939154
  | .revenueRegion =>
    ["“Revenue district” includes every city and district for which the county officers assess property and collect taxes or assessments."]
  -- CA:128@RTC128.1939154
  | .assessor =>
    ["“Assessor” means the assessing officer of a county, by whatever title he may be known."]
  -- CA:136@RTC136.19804114
  | .entryControls =>
    ["Whenever any taxes or assessments are entered on the roll under any provision of law, such taxes or assessments shall, notwithstanding any other provision of law to the contrary, be subject to all provions of this division."]
  -- CA:117@RTC117.1939154
  | .lienDate =>
    ["“Lien date” is the time when taxes for any fiscal year become a lien on property."]
  -- CA:118@RTC118.1939154
  | .assessmentYear =>
    ["“Assessment year” means the period beginning with a lien date and ending immediately prior to the succeeding lien date for taxes levied by the same agency."]
  -- CA:108@RTC108.1974311
  | .stateAppraiser =>
    ["“State-assessed property” means all property required to be assessed by the board under Section 19 of Article XIII of the Constitution and which is subject to local taxation."]
  -- CA:109@RTC109.1939154
  | .securedRoll =>
    ["“Roll” means the entire assessment roll. The “secured roll” is that part of the roll containing State assessed property and property the taxes on which are a lien on real property sufficient, in the opinion of the assessor, to secure payment of the taxes. The remainder of the roll is the “unsecured roll.” The “local roll” is those parts of the secured and unsecured roll containing property which it is the county assessor’s duty to assess. The “board roll” is that part of the secured roll containing State assessed property."]
  -- CA:109.5@RTC109.5.19711238
  | .machineRoll =>
    ["“Machine-prepared roll” means an assessment roll prepared by electronic data-processing equipment, bookkeeping machine, typewriter, or other mechanical device, and such a roll may be displayed in printed form, on microfilm, or by any other means that would make it readily available to the public in a legible form. When so prepared by the assessor, the roll need not contain provision for tax extensions, but the contents thereof may be reproduced by the auditor with provision for tax extensions. Upon such reproduction of the assessment data, the document with provision for tax extensions shall constitute the roll without prejudice to the roll status of the document without such provision."]
  -- CA:109.6@RTC109.6.1972776
  | .noPaper =>
    ["With the consent of the auditor and tax collector and approval of the board of supervisors, data normally appearing on an extended roll and abstract list may be retained in electronic data-processing equipment and no physical document need be prepared.",
     "Notwithstanding any other provisions of this code, where no physical document of the extended roll and abstract list is prepared, all entries required to be made on the extended roll and abstract list shall be entered into the electronic data-processing records.",
     "The data shall be so stored that it can be made readily available to the public in an understandable form."]
  -- CA:134@RTC134.197931
  | .unsecured =>
    ["“Unsecured property” is property:",
     "(a) The taxes on which are not a lien on real property sufficient, in the opinion of the assessor, to secure payment of the taxes.",
     "(b) The taxes on which were secured by real property on the lien date and which property was later acquired by the United States, the state, or by any county, city, school district or other public entity and the taxes required to be transferred to the unsecured roll pursuant to Article 5 (commencing with Section 5081) of Chapter 4 of Part 9."]
  -- CA:61@RTC61.20106542
  | .includedChange =>
    ["Except as otherwise provided in Section 62, change in ownership, as defined in Section 60, includes, but is not limited to:",
     "(a) The creation, renewal, sublease, assignment, or other transfer of the right to produce or extract oil, gas, or other minerals regardless of the period during which the right may be exercised. The balance of the property, other than the mineral rights, shall not be reappraised pursuant to this section.",
     "(b) The creation, renewal, extension, or assignment of a taxable possessory interest in tax exempt real property for any term. For purposes of this subdivision:",
     "(1) “Renewal” and “extension” do not include the granting of an option to renew or extend an existing agreement pursuant to which the term of possession of the existing agreement would, upon exercise of the option, be lengthened, whether the option is granted in the original agreement or subsequent thereto.",
     "(2) Any “renewal” or “extension” of a possessory interest during the reasonably anticipated term of possession used by the assessor to value that interest does not cause a change in ownership until the end of the reasonably anticipated term of possession used by the assessor to value that interest. At the end of the reasonably anticipated term of possession used by the assessor, a new base year value, based on a new reasonably anticipated term of possession, shall be established for the possessory interest.",
     "(3) “Assignment” of a possessory interest means the transfer of all rights held by a transferor in a possessory interest.",
     "(c) (1) (A) The creation of a leasehold interest in taxable real property for a term of 35 years or more (including renewal options).",
     "(B) The termination of a leasehold interest in taxable real property which had an original term of 35 years or more (including renewal options).",
     "(C) Any transfer of a leasehold interest having a remaining term of 35 years or more (including renewal options).",
     "(D) Any transfer of a lessor’s interest in taxable real property subject to a lease with a remaining term (including renewal options) of less than 35 years.",
     "(2) Only that portion of a property subject to that lease or transfer shall be considered to have undergone a change in ownership.",
     "(3) For the purpose of this subdivision, for 1979–80 and each year thereafter, it shall be conclusively presumed that all homes eligible for the homeowners’ exemption, other than manufactured homes located on rented or leased land and subject to taxation pursuant to Part 13 (commencing with Section 5800) and floating homes subject to taxation pursuant to Section 229, that are on leased land have a renewal option of at least 35 years on the lease of that land, whether or not in fact that renewal option exists in any contract or agreement.",
     "(d) (1) (A) A sublease of a taxable possessory interest in tax-exempt real property for a term, including renewal options, that exceeds half the length of the remaining term of the leasehold, including renewal options.",
     "(B) The termination of a sublease of a taxable possessory interest in tax-exempt property with an original term, including renewal options, that exceeds half the length of the remaining term of the leasehold, including renewal options.",
     "(C) Any transfer of a sublessee’s interest with a remaining term, including renewal options, that exceeds half of the remaining term of the leasehold.",
     "(2) Any transfer of a possessory interest in tax-exempt real property subject to a sublease with a remaining term, including renewal options, that does not exceed half the remaining term of the leasehold, including renewal options.",
     "(e) The creation, transfer, or termination of any joint tenancy interest, except as provided in subdivision (f) of Section 62, and in Section 63 and Section 65.",
     "(f) The creation, transfer, or termination of any tenancy-in-common interest, except as provided in subdivision (a) of Section 62 and in Section 63.",
     "(g) Any vesting of the right to possession or enjoyment of a remainder or reversionary interest that occurs upon the termination of a life estate or other similar precedent property interest, except as provided in subdivision (d) of Section 62 and in Section 63.",
     "(h) Any interests in real property that vest in persons other than the trustor (or, pursuant to Section 63, his or her spouse) when a revocable trust becomes irrevocable.",
     "(i) The transfer of stock of a cooperative housing corporation, vested with legal title to real property that conveys to the transferee the exclusive right to occupancy and possession of that property, or a portion thereof. A “cooperative housing corporation” is a real estate development in which membership in the corporation, by stock ownership, is coupled with the exclusive right to possess a portion of the real property.",
     "(j) The transfer of any interest in real property between a corporation, partnership, or other legal entity and a shareholder, partner, or any other person."]
  -- CA:62.11@RTC62.11.20072772
  | .redeemCertificate =>
    ["Change in ownership does not include the recordation of a certificate of sale pursuant to subdivision (a) of Section 729.040 of the Code of Civil Procedure, relating to property sold subject to the right of redemption, for the period in which the right of redemption exists."]
  -- CA:65@RTC65.198812711
  | .establishJoint =>
    ["(a) The creation, transfer, or termination of any joint tenancy is a change in ownership except as provided in this section, Section 62, and Section 63. Upon a change in ownership of a joint tenancy interest only the interest or portion which is thereby transferred from one owner to another owner shall be reappraised.",
     "(b) There shall be no change in ownership upon the creation or transfer of a joint tenancy interest if the transferor or transferors, after such creation or transfer, are among the joint tenants. Upon the creation of a joint tenancy interest described in this subdivision, the transferor or transferors shall be the “original transferor or transferors” for purposes of determining the property to be reappraised on subsequent transfers. The spouses of original transferors shall also be considered original transferors within the meaning of this section.",
     "(c) Upon the termination of an interest in any joint tenancy described in subdivision (b), the entire portion of the property held by the original transferor or transferors prior to the creation of the joint tenancy shall be reappraised unless it vests, in whole or in part, in any remaining original transferor, in which case there shall be no reappraisal. Upon the termination of the interest of the last surviving original transferor, there shall be a reappraisal of the interest then transferred and all other interests in the properties held by all original transferors which were previously excluded from reappraisal pursuant to this section.",
     "(d) Upon the termination of an interest held by other than the original transferor in any joint tenancy described in subdivision (b), there shall be no reappraisal if the entire interest is transferred either to an original transferor or to all remaining joint tenants, provided that one of the remaining joint tenants is an original transferor.",
     "(e) For purposes of this section, for joint tenancies created on or before March 1, 1975, it shall be rebuttably presumed that each joint tenant holding an interest in property as of March 1, 1975, shall be an “original transferor.” This presumption is not applicable to joint tenancies created after March 1, 1975."]
  -- CA:66@RTC66.19999415
  | .employeePlan =>
    ["Change in ownership does not include any of the following:",
     "(a) The creation, vesting, transfer, distribution, or termination of a participant’s or beneficiary’s interest in an employee benefit plan.",
     "(b) Any contribution of real property to an employee benefit plan.",
     "(c) Any acquisition by an employee benefit plan of the stock of the employer corporation pursuant to which the employee benefit plan obtains direct or indirect ownership or control of more than 50 percent of the voting stock of the employer corporation.",
     "As used in this section, the terms “employer,” “employee benefit plan,” “participant,” and “beneficiary” shall be defined as they are defined in the Employee Retirement Income Security Act of 1974."]
  -- CA:67@RTC67.1979242
  | .buyProperty =>
    ["“Purchased” or “purchase” means a change in ownership for consideration."]
  -- CA:65.1@RTC65.1.198111415
  | .smallerPortion =>
    ["(a) Except for a joint tenancy interest described in subdivision (f) of Section 62, when an interest in a portion of real property is purchased or changes ownership, only the interest or portion transferred shall be reappraised. A purchase or change in ownership of an interest with a market value of less than 5 percent of the value of the total property shall not be reappraised if the market value of the interest transferred is less than ten thousand dollars ($10,000) provided, however, that transfers during any one assessment year shall be cumulated for the purpose of determining the percentage interests and value transferred.",
     "(b) If a unit or lot within a cooperative housing corporation, community apartment project, condominium, planned unit development, shopping center, industrial park, or other residential, commercial, or industrial land subdivision complex with common areas or facilities is purchased or changes ownership, then only the unit or lot transferred and the share in the common area reserved as an appurtenance of such unit or lot shall be reappraised.",
     "Notwithstanding any other provision of law, the increase in property taxes resulting from such reappraisal shall be applied by the owner of such property to the tenant-shareholder, lessee, or occupant of such individual unit or lot only, and shall not be prorated among all other units or lots of such property."]
  -- CA:62.3@RTC62.3.20127811
  | .otherTenantDied =>
    ["(a) Notwithstanding any other provision in this chapter, a change in ownership shall not include a transfer of a cotenancy interest in real property from one cotenant to the other that takes effect upon the death of the transferor cotenant if all of the following conditions apply:",
     "(1) The transfer is solely by and between two individuals who together own 100 percent of the real property in joint tenancy or as tenants in common.",
     "(2) As a result of the death of the transferor cotenant, the deceased cotenant’s tenancy in common or joint tenancy interest in the real property is transferred to the surviving cotenant, which results in the surviving cotenant holding a 100-percent ownership interest in the real property immediately after the transfer, thereby terminating the cotenancy.",
     "(3) For the one-year period immediately preceding the transfer, the real property was coowned by the transferor and the transferee, and both cotenants have been the owners of record of that real property.",
     "(4) The real property constituted the principal residence of both cotenants immediately preceding the transferor cotenant’s death.",
     "(5) The transferor and the transferee continuously resided at that residence for the one-year period immediately preceding the transfer.",
     "(6) The transferee has signed, under penalty of perjury, an affidavit affirming that he or she continuously resided with the transferor at the residence for the one-year period immediately preceding the transfer.",
     "(b) A transfer of cotenancy interest in real property from one cotenant to the other shall take effect upon the death of the transferor cotenant under any of the following circumstances:",
     "(1) Pursuant to the transferor cotenant’s will or trust, upon the death of the transferor cotenant.",
     "(2) Through intestate succession from the transferor cotenant.",
     "(3) By operation of law, upon the death of the transferor cotenant.",
     "(c) The exclusion provided by this section shall not apply to any transfer of real property interests for which a separate exclusion in this chapter applies.",
     "(d) For purposes of this section, both of the following apply:",
     "(1) “Cotenancy interest” means an interest in real property held only as tenants in common or joint tenants.",
     "(2) “Principal residence” means a dwelling eligible for either the homeowners’ exemption or the disabled veterans’ exemption.",
     "(e) This section shall only apply to transfers that occur on or after January 1, 2013."]
  -- US:6045
  | .realEstateStatement =>
    ["Every person doing business as a broker shall, when required by the Secretary, make a return, in accordance with such regulations as the Secretary may prescribe, showing the name and address of each customer, with such details regarding gross proceeds and such other information as the Secretary may by forms or regulations require with respect to such business.",
     "Every person required to make a return under subsection (a) shall furnish to each customer whose name is required to be set forth in such return a written statement showing—",
     "the name, address, and phone number of the information contact of the person required to make such return, and",
     "the information required to be shown on such return with respect to such customer.",
     "The written statement required under the preceding sentence shall be furnished to the customer on or before February 15 of the year following the calendar year for which the return under subsection (a) was required to be made. In the case of a consolidated reporting statement (as defined in regulations) with respect to any customer, any statement which would otherwise be required to be furnished on or before January 31 of a calendar year with respect to any item reportable to the taxpayer shall instead be required to be furnished on or before February 15 of such calendar year if furnished with such consolidated reporting statement.",
     "For purposes of this section—",
     "The term “broker” includes—",
     "a dealer,",
     "a barter exchange,",
     "any person who (for consideration) regularly acts as a middleman with respect to property or services, and",
     "any person who (for consideration) is responsible for regularly providing any service effectuating transfers of digital assets on behalf of another person.",
     "A person shall not be treated as a broker with respect to activities consisting of managing a farm on behalf of another person.",
     "The term “customer” means any person for whom the broker has transacted any business.",
     "The term “barter exchange” means any organization of members providing property or services who jointly contract to trade or barter such property or services.",
     "The term “person” includes any governmental unit and any agency or instrumentality thereof.",
     "If any broker—",
     "transfers securities of a customer for use in a short sale or similar transaction, and",
     "receives (on behalf of the customer) a payment in lieu of—",
     "a dividend,",
     "tax-exempt interest, or",
     "such other items as the Secretary may prescribe by regulations,",
     "during the period such short sale or similar transaction is open, the broker shall furnish such customer a written statement (in the manner as the Secretary shall prescribe by regulations) identifying such payment as being in lieu of the dividend, tax-exempt interest, or such other item. The written statement required under the preceding sentence shall be furnished on or before February 15 of the year following the calendar year in which the payment was made. The Secretary may prescribe regulations which require the broker to make a return which includes the information contained in such written statement.",
     "In the case of a real estate transaction, the real estate reporting person shall file a return under subsection (a) and a statement under subsection (b) with respect to such transaction.",
     "For purposes of this subsection, the term “real estate reporting person” means any of the following persons involved in a real estate transaction in the following order:",
     "the person (including any attorney or title company) responsible for closing the transaction,",
     "the mortgage lender,",
     "the seller’s broker,",
     "the buyer’s broker, or",
     "such other person designated in regulations prescribed by the Secretary.",
     "Any person treated as a real estate reporting person under the preceding sentence shall be treated as a broker for purposes of subsection (c)(1).",
     "It shall be unlawful for any real estate reporting person to separately charge any customer for complying with any requirement of paragraph (1). Nothing in this paragraph shall be construed to prohibit the real estate reporting person from taking into account its cost of complying with such requirement in establishing its charge (other than a separate charge for complying with such requirement) to any customer for performing services in the case of a real estate transaction.",
     "In the case of a real estate transaction involving a residence, the real estate reporting person shall include the following information on the return under subsection (a) and on the statement under subsection (b):",
     "The portion of any real property tax which is treated as a tax imposed on the purchaser by reason of section 164(d)(1)(B).",
     "Whether or not the financing (if any) of the seller was federally-subsidized indebtedness (as defined in section 143(m)(3)).",
     "Paragraph (1) shall not apply to any sale or exchange of a residence for $250,000 or less if the person referred to in paragraph (2) receives written assurance in a form acceptable to the Secretary from the seller that—",
     "such residence is the principal residence (within the meaning of section 121) of the seller,",
     "if the Secretary requires the inclusion on the return under subsection (a) of information as to whether there is federally subsidized mortgage financing assistance with respect to the mortgage on residences, that there is no such assistance with respect to the mortgage on such residence, and",
     "the full amount of the gain on such sale or exchange is excludable from gross income under section 121.",
     "If such assurance includes an assurance that the seller is married, the preceding sentence shall be applied by substituting “$500,000” for “$250,000”. The Secretary may by regulation increase the dollar amounts under this subparagraph if the Secretary determines that such an increase will not materially reduce revenues to the Treasury.",
     "For purposes of this paragraph, the term “seller” includes the person relinquishing the residence in an exchange.",
     "Any person engaged in a trade or business and making a payment (in the course of such trade or business) to which this subsection applies shall file a return under subsection (a) and a statement under subsection (b) with respect to such payment.",
     "This subsection shall apply to any payment to an attorney in connection with legal services (whether or not such services are performed for the payor).",
     "This subsection shall not apply to the portion of any payment which is required to be reported under section 6041(a) (or would be so required but for the dollar limitation contained therein) or section 6051.",
     "If a broker is otherwise required to make a return under subsection (a) with respect to the gross proceeds of the sale of a covered security, the broker shall include in such return the information described in paragraph (2).",
     "The information required under paragraph (1) to be shown on a return with respect to a covered security of a customer shall include the customer’s adjusted basis in such security and whether any gain or loss with respect to such security is long-term or short-term (within the meaning of section 1222).",
     "For purposes of subparagraph (A)—",
     "The customer’s adjusted basis shall be determined—",
     "in the case of any security (other than any stock for which an average basis method is permissible under section 1012), in accordance with the first-in first-out method unless the customer notifies the broker by means of making an adequate identification of the stock sold or transferred, and",
     "in the case of any stock for which an average basis method is permissible under section 1012, in accordance with the broker’s default method unless the customer notifies the broker that he elects another acceptable method under section 1012 with respect to the account in which such stock is held.",
     "Except as otherwise provided by the Secretary, the customer’s adjusted basis shall be determined without regard to section 1091 (relating to loss from wash sales of stock or securities) unless the transactions occur in the same account with respect to identical securities.",
     "Except as otherwise provided by the Secretary, the customer’s adjusted basis shall be determined by treating any incorrect dollar amount which is not required to be corrected by reason of section 6721(c)(3) or section 6722(c)(3) as the correct amount.",
     "For purposes of this subsection—",
     "The term “covered security” means any specified security acquired on or after the applicable date if such security—",
     "was acquired through a transaction in the account in which such security is held, or",
     "was transferred to such account from an account in which such security was a covered security, but only if the broker received a statement under section 6045A with respect to the transfer.",
     "The term “specified security” means—",
     "any share of stock in a corporation,",
     "any note, bond, debenture, or other evidence of indebtedness,",
     "any commodity, or contract or derivative with respect to such commodity, if the Secretary determines that adjusted basis reporting is appropriate for purposes of this subsection,",
     "any digital asset, and",
     "any other financial instrument with respect to which the Secretary determines that adjusted basis reporting is appropriate for purposes of this subsection.",
     "The term “applicable date” means—",
     "January 1, 2011 , in the case of any specified security which is stock in a corporation (other than any stock described in clause (ii)),",
     "January 1, 2012 , in the case of any stock for which an average basis method is permissible under section 1012,",
     "January 1, 2023 , in the case of any specified security which is a digital asset, and",
     "January 1, 2013 , or such later date determined by the Secretary in the case of any other specified security.",
     "Except as otherwise provided by the Secretary, the term “digital asset” means any digital representation of value which is recorded on a cryptographically secured distributed ledger or any similar technology as specified by the Secretary.",
     "In the case of the sale of a covered security acquired by an S corporation (other than a financial institution) after December 31, 2011 , such S corporation shall be treated in the same manner as a partnership for purposes of this section.",
     "In the case of a short sale, reporting under this section shall be made for the year in which such sale is closed.",
     "For purposes of this subsection, stock acquired before January 1, 2012 , in connection with a dividend reinvestment plan shall be treated as stock described in clause (ii) of paragraph (3)(C) (unless the broker with respect to such stock elects not to have this paragraph apply with respect to such stock).",
     "For purposes of this section, if a covered security is acquired or disposed of pursuant to the exercise of an option that was granted or acquired in the same account as the covered security, the amount received with respect to the grant or paid with respect to the acquisition of such option shall be treated as an adjustment to gross proceeds or as an adjustment to basis, as the case may be.",
     "In the case of the lapse (or closing transaction (as defined in section 1234(b)(2)(A))) of an option on a specified security or the exercise of a cash-settled option on a specified security, reporting under subsections (a) and (g) with respect to such option shall be made for the calendar year which includes the date of such lapse, closing transaction, or exercise.",
     "Paragraphs (1) and (2) shall not apply to any option which is granted or acquired before January 1, 2013 .",
     "For purposes of this subsection, the terms “covered security” and “specified security” shall have the meanings given such terms in subsection (g)(3)."]
  -- CA:75.18@RTC75.18.19954994
  | .firstHalf =>
    ["On and after July 1, 1997, if the actual date of the most recent change in ownership or completion of new construction entered on the supplemental roll occurs between January 1, and June 30, then the new base year value shall be adjusted on the January 1 following the change in ownership or completion of new construction by the inflation factor, which shall be determined as provided in subdivision (a) of Section 51."]
  -- CA:64@RTC64.199983170
  | .control =>
    ["(a) Except as provided in subdivision (i) of Section 61 and subdivisions (c) and (d) of this section, the purchase or transfer of ownership interests in legal entities, such as corporate stock or partnership or limited liability company interests, shall not be deemed to constitute a transfer of the real property of the legal entity. This subdivision is applicable to the purchase or transfer of ownership interests in a partnership without regard to whether it is a continuing or a dissolved partnership.",
     "(b) Any corporate reorganization, where all of the corporations involved are members of an affiliated group, and that qualifies as a reorganization under Section 368 of the United States Internal Revenue Code and that is accepted as a nontaxable event by similar California statutes, or any transfer of real property among members of an affiliated group, or any reorganization of farm credit institutions pursuant to the federal Farm Credit Act of 1971 (Public Law 92-181), as amended, shall not be a change of ownership. The taxpayer shall furnish proof, under penalty of perjury, to the assessor that the transfer meets the requirements of this subdivision.",
     "For purposes of this subdivision, “affiliated group” means one or more chains of corporations connected through stock ownership with a common parent corporation if both of the following conditions are met:",
     "(1) One hundred percent of the voting stock, exclusive of any share owned by directors, of each of the corporations, except the parent corporation, is owned by one or more of the other corporations.",
     "(2) The common parent corporation owns, directly, 100 percent of the voting stock, exclusive of any shares owned by directors, of at least one of the other corporations.",
     "(c) (1) When a corporation, partnership, limited liability company, other legal entity, or any other person obtains control through direct or indirect ownership or control of more than 50 percent of the voting stock of any corporation, or obtains a majority ownership interest in any partnership, limited liability company, or other legal entity through the purchase or transfer of corporate stock, partnership, or limited liability company interest, or ownership interests in other legal entities, including any purchase or transfer of 50 percent or less of the ownership interest through which control or a majority ownership interest is obtained, the purchase or transfer of that stock or other interest shall be a change of ownership of the real property owned by the corporation, partnership, limited liability company, or other legal entity in which the controlling interest is obtained.",
     "(2) On or after January 1, 1996, when an owner of a majority ownership interest in any partnership obtains all of the remaining ownership interests in that partnership or otherwise becomes the sole partner, the purchase or transfer of the minority interests, subject to the appropriate application of the step-transaction doctrine, shall not be a change in ownership of the real property owned by the partnership.",
     "(d) If property is transferred on or after March 1, 1975, to a legal entity in a transaction excluded from change in ownership by paragraph (2) of subdivision (a) of Section 62, then the persons holding ownership interests in that legal entity immediately after the transfer shall be considered the “original coowners.” Whenever shares or other ownership interests representing cumulatively more than 50 percent of the total interests in the entity are transferred by any of the original coowners in one or more transactions, a change in ownership of that real property owned by the legal entity shall have occurred, and the property that was previously excluded from change in ownership under the provisions of paragraph (2) of subdivision (a) of Section 62 shall be reappraised.",
     "The date of reappraisal shall be the date of the transfer of the ownership interest representing individually or cumulatively more than 50 percent of the interests in the entity.",
     "A transfer of shares or other ownership interests that results in a change in control of a corporation, partnership, limited liability company, or any other legal entity is subject to reappraisal as provided in subdivision (c) rather than this subdivision.",
     "(e) To assist in the determination of whether a change of ownership has occurred under subdivisions (c) and (d), the Franchise Tax Board shall include a question in substantially the following form on returns for partnerships, banks, and corporations (except tax-exempt organizations):",
     "If the corporation (or partnership or limited liability company) owns real property in California, has cumulatively more than 50 percent of the voting stock (or more than 50 percent of total interest in both partnership or limited liability company capital and partnership or limited liability company profits) (1) been transferred by the corporation (or partnership or limited liability company) since March 1, 1975, or (2) been acquired by another legal entity or person during the year? (See instructions.)",
     "If the entity answers “yes” to (1) or (2) in the above question, then the Franchise Tax Board shall furnish the names and addresses of that entity and of the stock or partnership or limited liability company ownership interest transferees to the State Board of Equalization."]
  -- CA:64.1@RTC64.1.20214242
  | .flipOne =>
    ["(a) (1) Notwithstanding paragraph (1) of subdivision (c) of Section 64, in the case of a legal entity that owns an active solar energy system pursuant to a partnership flip transaction, neither an initial transfer of a capital and profits interest in the legal entity, nor any subsequent change in the allocation of the capital and profits of the legal entity among the members, shall be deemed to constitute a transfer of control of, or of a majority interest in, the legal entity.",
     "(2) Paragraph (1) shall not apply to any real property owned by the legal entity other than the active solar energy system. Real property owned by the legal entity, other than the active solar energy system, shall be deemed to undergo a change in ownership to the extent otherwise provided under subdivision (c) of Section 64.",
     "(3) Paragraph (1) shall not apply to more than one partnership flip transaction with respect to any portion of an active solar energy system.",
     "(b) For purposes of this section, all of the following definitions apply:",
     "(1) “Active solar energy system” has the same meaning as defined in Section 73.",
     "(2) “Initial transfer” means a transfer or series of transfers of an interest in a partnership or limited liability company used to own the active solar energy system and that commence prior to the date that the active solar energy system is placed in service for federal income tax purposes.",
     "(3) “Partnership flip transaction” means a financing arrangement that meets all of the following requirements:",
     "(A) A developer of an active solar energy system and one or more unrelated parties enter into the financing arrangement.",
     "(B) As part of the initial transfer, the unrelated party or parties agree to provide a capital contribution, or a series of contributions, to a partnership or limited liability company in exchange for, on a cumulative basis, an interest in a majority of the tax attributes, such as federal tax credits, depreciation, and a majority of either, or both, the capital and profits of the entity.",
     "(C) The unrelated party or parties receive the tax attributes until the party or parties achieve a preestablished yield or until after a preestablished period of time, at which time the tax attributes are reduced, and the developer obtains a majority of both the capital and profit interests of the partnership or limited liability company.",
     "(c) If the parties to a partnership flip transaction sell or exchange ownership of the partnership or limited liability company in a transaction or series of transactions, that are separate and apart from the partnership flip transaction conducted pursuant to this section, in such a manner that a change in ownership of the partnership or limited liability company occurs under paragraph (1) of subdivision (c) of Section 64, then paragraph (1) of subdivision (a) shall not apply to that transaction or transactions.",
     "(d) Nothing in this section shall be construed to exclude from a change in ownership any other transfer or change in the allocation in the interest in profits and losses, or the ownership interests, in an active solar energy system that is not a partnership flip transaction."]
  -- CA:480.1@RTC480.1.20183758
  | .buyerNotifies =>
    ["(a) Whenever there is a change in control of any corporation, partnership, limited liability company, or other legal entity, as defined in subdivision (c) of Section 64, a signed change in ownership statement as provided for in subdivision (b), shall be filed by the person or legal entity acquiring ownership control of the corporation, partnership, limited liability company, or other legal entity with the board at its office in Sacramento within 90 days from the date of the change in control of the corporation, partnership, limited liability company, or other legal entity. The statement shall list all counties in which the corporation, partnership, limited liability company, or legal entity owns real property.",
     "(b) The change in ownership statement as required pursuant to subdivision (a), shall be declared to be true under penalty of perjury and shall give such information relative to the ownership control acquisition transaction as the board shall prescribe after consultation with the California Assessors’ Association. The information shall include, but not be limited to, a description of the property owned by the corporation, partnership, limited liability company, or other legal entity, the parties to the transaction, and the date of the ownership control acquisition. The change in ownership statement shall not include any question which is not germane to the assessment function. The statement shall contain a notice that is printed, with the title in at least 12-point boldface type and the body in at least 8-point boldface type, in the following form:",
     "“Important Notice”",
     "“The law requires any person or legal entity acquiring ownership control in any corporation, partnership, limited liability company, or other legal entity owning real property in California subject to local property taxation to complete and file a change in ownership statement with the State Board of Equalization at its office in Sacramento. The change in ownership statement must be filed within 90 days from the date of the change in control of a corporation, partnership, limited liability company, or other legal entity. The law further requires that a change in ownership statement be completed and filed whenever a written request is made therefor by the State Board of Equalization, regardless of whether a change in control of the legal entity has occurred. The failure to file a change in ownership statement within 90 days from the earlier of the date of the change in control of the corporation, partnership, limited liability company, or other legal entity, or the date of a written request by the State Board of Equalization, results in a penalty of 10 percent of the taxes applicable to the new base year value reflecting the change in control of the real property owned by the corporation, partnership, limited liability company, or legal entity (or 10 percent of the current year’s taxes on that property if no change in control occurred). This penalty will be added to the assessment roll and shall be collected like any other delinquent property taxes, and be subject to the same penalties for nonpayment.”",
     "(c) In the case of a corporation, the change in ownership statement shall be signed either by an officer of the corporation or an employee or agent who has been designated in writing by the board of directors to sign such statements on behalf of the corporation. In the case of a partnership, limited liability company, or other legal entity, the statement shall be signed by an officer, partner, manager, or an employee or agent who has been designated in writing by the partnership, limited liability company, or legal entity.",
     "(d) No person or entity acting for or on behalf of the parties to a transfer of real property shall incur liability for the consequences of assistance rendered to the transferee in preparation of any change in ownership statement, and no action may be brought or maintained against any person or entity as a result of that assistance.",
     "Nothing in this section shall create a duty, either directly or by implication, that such assistance be rendered by any person or entity acting for or on behalf of parties to a transfer of real property.",
     "(e) The board or assessors may inspect any and all records and documents of a corporation, partnership, limited liability company, or legal entity to ascertain whether a change in control as defined in subdivision (c) of Section 64 has occurred. The corporation, partnership, limited liability company, or legal entity shall upon request, make those documents available to the board during normal business hours.",
     "(f) Notwithstanding Section 20, for purposes of this section “State Board of Equalization” and “board” mean the State Board of Equalization."]
  -- CA:480.2@RTC480.2.20183759
  | .entityNotifies =>
    ["(a) Whenever there is a change in ownership of any corporation, partnership, limited liability company, or other legal entity, as defined in subdivision (d) of Section 64, a signed change in ownership statement as provided in subdivision (b) shall be filed by the corporation, partnership, limited liability company, or other legal entity with the board at its office in Sacramento within 90 days from the date of the change in ownership of the corporation, partnership, limited liability company, or other legal entity. The statement shall list all counties in which the corporation, partnership, limited liability company, or legal entity owns real property.",
     "(b) The change in ownership statement required pursuant to subdivision (a) shall be declared to be true and under penalty of perjury and shall give such information relative to the ownership interest acquisition transaction as the board shall prescribe after consultation with the California Assessors’ Association. The information shall include, but not be limited to, a description of the property owned by the corporation, partnership, limited liability company, or other legal entity, the parties to the transaction, the date of the ownership interest acquisition, and a listing of the “original coowners” of the corporation, partnership, limited liability company, or other legal entity prior to the transaction. The change in ownership statement shall not include any question which is not germane to the assessment function. The statement shall contain a notice that is printed, with the title in at least 12-point boldface type and the body in at least 8-point boldface type, in the following form:",
     "“Important Notice”",
     "“The law requires any corporation, partnership, limited liability company, or other legal entity owning real property in California subject to local property taxation and transferring shares or other ownership interest in such legal entity which constitute a change in ownership pursuant to subdivision (d) of Section 64 of the Revenue and Taxation Code to complete and file a change in ownership statement with the State Board of Equalization at its office in Sacramento. The change in ownership statement must be filed within 90 days from the date that shares or other ownership interests representing cumulatively more than 50 percent of the total control or ownership interests in the entity are transferred by any of the original coowners in one or more transactions. The law further requires that a change in ownership statement be completed and filed whenever a written request is made therefor by the State Board of Equalization, regardless of whether a change in ownership of the legal entity has occurred. The failure to file a change in ownership statement within 90 days from the earlier of the date of the change in ownership of the corporation, partnership, limited liability company, or other legal entity, or the date of a written request by the Board of Equalization, results in a penalty of 10 percent of the taxes applicable to the new base year value reflecting the change in ownership of the real property owned by the corporation, partnership, limited liability company, or legal entity (or 10 percent of the current year’s taxes on that real property if no change in ownership occurred). This penalty will be added to the assessment roll and shall be collected like any other delinquent property taxes, and be subject to the same penalties for nonpayment.”",
     "(c) In the case of a corporation, the change in ownership statement shall be signed either by an officer of the corporation or an employee or agent who has been designated in writing by the board of directors to sign such statements on behalf of the corporation. In the case of a partnership, limited liability company, or other legal entity, the statement shall be signed by an officer, partner, manager, or an employee or agent who has been designated in writing by the partnership, limited liability company, or legal entity.",
     "(d) No person or entity acting for or on behalf of the parties to a transfer of real property shall incur liability for the consequences of assistance rendered to the transferee in preparation of any change in ownership statement, and no action may be brought or maintained against any person or entity as a result of that assistance.",
     "Nothing in this section shall create a duty, either directly or by implication, that such assistance be rendered by any person or entity acting for or on behalf of parties to a transfer of real property.",
     "(e) The board or assessors may inspect any and all records and documents of a corporation, partnership, limited liability company, or legal entity to ascertain whether a change in ownership as defined in subdivision (d) of Section 64 has occurred. The corporation, partnership, limited liability company, or legal entity shall upon request, make those documents available to the board during normal business hours.",
     "(f) Notwithstanding Section 20, for purposes of this section “State Board of Equalization” and “board” mean the State Board of Equalization."]
  -- CA:480@RTC480.20154546
  | .countyStatement =>
    ["(a) Whenever there occurs any change in ownership of real property, a manufactured home, or a floating home that is subject to local property taxation and is assessed by the county assessor, the transferee shall file a signed change in ownership statement in the county where the real property, manufactured home, or floating home is located, as provided for in subdivision (c). In the case of a change in ownership where the transferee is not locally assessed, no change in ownership statement is required.",
     "(b) The personal representative shall file a change in ownership statement with the county recorder or assessor in each county in which the decedent owned real property at the time of death that is subject to probate proceedings. The statement shall be filed prior to or at the time the inventory and appraisal is filed with the court clerk. In all other cases in which an interest in real property is transferred by reason of death, including a transfer through the medium of a trust, the change in ownership statement or statements shall be filed by the trustee (if the property was held in trust) or the transferee with the county recorder or assessor in each county in which the decedent owned an interest in real property within 150 days after the date of death.",
     "(c) Except as provided in subdivision (d), the change in ownership statement as required pursuant to subdivision (a) shall be declared to be true under penalty of perjury and shall give that information relative to the real property, manufactured home, or floating home acquisition transaction as the board shall prescribe after consultation with the California Assessors’ Association. The information shall include, but not be limited to, a description of the property, the parties to the transaction, the date of acquisition, the amount, if any, of the consideration paid for the property, whether paid in money or otherwise, and the terms of the transaction. The change in ownership statement shall not include any question that is not germane to the assessment function. The statement shall contain a notice informing the transferee of the property tax relief available under Section 69.5. The statement shall contain a notice that is printed, with the title in at least 12-point boldface type and the body in at least 8-point boldface type, in the following form:",
     "“Important Notice”",
     "",
     "“The law requires any transferee acquiring an interest in real property, manufactured home, or floating home subject to local property taxation, and that is assessed by the county assessor, to file a change in ownership statement with the county recorder or assessor. The change in ownership statement must be filed at the time of recording or, if the transfer is not recorded, within 90 days of the date of the change in ownership, except that where the change in ownership has occurred by reason of death the statement shall be filed within 150 days after the date of death or, if the estate is probated, shall be filed at the time the inventory and appraisal is filed. The failure to file a change in ownership statement within 90 days from the date a written request is mailed by the assessor results in a penalty of either: (1) one hundred dollars ($100), or (2) 10 percent of the taxes applicable to the new base year value reflecting the change in ownership of the real property, manufactured home, or floating home, whichever is greater, but not to exceed five thousand dollars ($5,000) if the property is eligible for the homeowners’ exemption or twenty thousand dollars ($20,000) if the property is not eligible for the homeowners’ exemption if that failure to file was not willful. This penalty will be added to the assessment roll and shall be collected like any other delinquent property taxes, and be subject to the same penalties for nonpayment.”",
     "(d) The change in ownership statement may be attached to or accompany the deed or other document evidencing a change in ownership filed for recording, in which case the notice, declaration under penalty of perjury, and any information contained in the deed or other transfer document otherwise required by subdivision (c) may be omitted.",
     "(e) If the document evidencing a change in ownership is recorded in the county recorder’s office, then the statement shall be filed with the recorder at the time of recordation. However, the recordation of the deed or other document evidencing a change in ownership shall not be denied or delayed because of the failure to file a change of ownership statement, or filing of an incomplete statement, in accordance with this subdivision. If the document evidencing a change in ownership is not recorded or is recorded without the concurrent filing of a change in ownership statement, then the statement shall be filed with the assessor no later than 90 days from the date the change in ownership occurs, except that where the change in ownership has occurred by reason of death the statement shall be filed within 150 days after the date of death or, if the estate is probated, shall be filed at the time the inventory and appraisal is filed.",
     "(f) Whenever a change in ownership statement is filed with the county recorder’s office, the recorder shall transmit, as soon as possible, the original statement or a true copy thereof to the assessor along with a copy of every recorded document as required by Section 255.7.",
     "(g) (1) The change in ownership statement may be filed with the assessor through the United States mail, properly addressed with the postage prepaid.",
     "(2) A change in ownership statement that is filed with the assessor, as authorized by paragraph (1), shall be deemed filed on either the date of the postmark affixed by the United States Postal Service containing the statement or on the date certified by a bona fide private courier service on the envelope containing the statement.",
     "(h) In the case of a corporation, the change in ownership statement shall be signed either by an officer of the corporation or an employee or agent who has been designated in writing by the board of directors to sign those statements on behalf of the corporation. In the case of a partnership, limited liability company, or other legal entity, the statement shall be signed by an officer, partner, manager, or an employee or agent who has been designated in writing by the partnership, limited liability company, or legal entity.",
     "(i) No person or entity acting for or on behalf of the parties to a transfer of real property shall incur liability for the consequences of assistance rendered to the transferee in preparation of any change in ownership statement, and no action may be brought or maintained against any person or entity as a result of that assistance.",
     "Nothing in this section shall create a duty, either directly or by implication, that the assistance be rendered by any person or entity acting for or on behalf of parties to a transfer of real property."]
  -- CA:480.3@RTC480.3.2009677
  | .preliminary =>
    ["(a) Each county assessor and recorder shall make available, without charge and upon request, a form entitled “Preliminary Change of Ownership Report,” which transferees of real property shall complete and may file with the recorder concurrent with the recordation of any document effecting a change in ownership. The form shall be signed by the transferee or an officer of the transferee certifying that the information provided on the form is, to the best of his or her knowledge and belief, true, correct, and complete. The form shall not be signed by an agent acting for a transferee.",
     "(b) If a document evidencing a change in ownership is presented to the recorder for recordation without the concurrent filing of a preliminary change in ownership report, the recorder may charge an additional recording fee of twenty dollars ($20).",
     "(c) Noncompliance with this section by the transferee shall not delay or preclude the recordation of documents if the additional fee specified in subdivision (b) is tendered.",
     "(d) The authority to obtain information pursuant to this section is in addition to, and not in lieu of, any existing authority the assessor has under this article.",
     "(e) In cases where the county tax collector files purchaser’s deeds with respect to a sale for defaulted taxes, the information given to the assessor pursuant to Sections 3716 and 3811 shall be deemed to constitute compliance with this section.",
     "(f) The filing of a preliminary change of ownership report or the payment of an additional recording fee shall not be required of any intermediate transferee of property, or of any trustee issuing a trustee’s deed to the mortgagee or beneficiary of a mortgage or deed of trust, or his or her assignees, pursuant to the exercise of a power of sale contained in a deed of trust or mortgage pursuant to Chapter 2 (commencing with Section 2920) of Title 14 of Part 4 of Division 3 of the Civil Code. For purposes of this subdivision, “intermediate transferee” means any transferee who is acting as both a transferee and the transferor of the same property as part of a series of simultaneous transfers which affect that property and who records the transfer documents and any other recorded documents related to the transfer in consecutive order at one time.",
     "(g) Except as prescribed in subdivisions (e) and (f), this section shall apply to changes of ownership occurring on or after July 1, 1985."]
  -- CA:480.4@RTC480.4.2009678
  | .uniformReport =>
    ["(a) The preliminary change of ownership report referred to in Section 480.3 shall give information relative to the transfer. The information shall include, but not be limited to, a description of the property, the parties to the transaction, the date of acquisition, the amount, if any, of the consideration paid for the property, whether paid in money or otherwise, and the terms of the transaction. The preliminary change in ownership report shall not include any question that is not germane to the assessment function.",
     "(b) The State Board of Equalization, after consultation with the California Assessors’ Association and interested parties, shall prescribe the preliminary change of ownership report for the purpose of maintaining statewide uniformity in the contents of the report."]
  -- CA:480.5@RTC480.5.19908923
  | .leaseOfExempt =>
    ["(a) Every owner of tax-exempt real property shall report to the local assessor the creation, renewal, sublease, or assignment of any lease, sublease, license, use permit, or other document which conveys the right to use that real property within 60 days of the transaction. The report shall include all of the following:",
     "(1) The name and address of the owner.",
     "(2) The names and addresses of all other parties to the transaction, including an identification of each party and of his or her possessory interest.",
     "(3) The type of transaction, whether creation, renewal, sublease, or assignment.",
     "(4) A description of the property.",
     "(5) The date of the transaction.",
     "(6) The terms of the transaction, including all of the following:",
     "(A) The consideration for the possessory interest, whether paid in money or otherwise.",
     "(B) The term of the possessory interest, including any renewal or extension options.",
     "(C) If a sublease, the original term, the remaining term, and the consideration paid for the master lease.",
     "(D) If an assignment, the original term, the remaining term, and the consideration paid for the underlying lease.",
     "(b) This section shall be applicable only in those counties in which the board of supervisors, by ordinance or resolution, specifically elects to have this section applicable in the county."]
  -- CA:480.6@RTC480.6.19961714
  | .governmental =>
    ["(a) Notwithstanding any other provision of law, a holder of a possessory interest in real property that is owned by a state or local governmental entity is not required to file a preliminary change in ownership report or change in ownership statement with respect to any renewal of that possessory interest. Instead, every state or local governmental entity that is the fee owner of real property in which one or more taxable possessory interests have been created shall either file any preliminary change in ownership report or change in ownership statement otherwise required to be filed with respect to any renewal of a possessory interest, or annually file with the county assessor, no later than the 15th day of the first month following the month in which the lien date occurs, a real property usage report. The report shall include all of the following information:",
     "(1) The name and address of the fee owner of the real property.",
     "(2) The name and address of each holder of a possessory interest in the real property.",
     "(3) The types of transactions in which the holders of the possessory interests acquired those interests, whether creations, renewals, subleases, or assignments.",
     "(4) The description of the subject real property.",
     "(5) The date of each transaction in which a holder of a possessory interest in the real property acquired that interest.",
     "(6) The terms of each transaction described in paragraph (5), including all the following:",
     "(A) The consideration given for the possessory interest, whether paid in money or otherwise.",
     "(B) The terms of the possessory interest, including any renewal or extension option.",
     "(C) For any subleases, the original term and remaining term of the sublease, and the consideration paid for the master lease.",
     "(D) For any assignments, the original term and remaining term of the assignment, and the consideration paid for the underlying lease.",
     "(b) The failure of a state or local governmental entity to comply with this filing requirement shall not give rise to any interest or penalties assessed against the holder of the possessory interest."]
  -- CA:480.7@RTC480.7.19959332
  | .insuranceTransfer =>
    ["(a) On or after January 1, 1996, in addition to any filing required to be made pursuant to Section 441, 480, 480.1, or 480.2, any domestic life insurance company that has established a separate account pursuant to Section 10506 of the Insurance Code, or any foreign life insurance company that has established a separate account pursuant to the corresponding insurance laws of its state of domicile, shall file with the assessor a signed statement of transfer as described in subdivision (b) with respect to any transfer of real property, located within the county, to or from that separate account.",
     "(b) The statement of transfer required to be filed by subdivision (a) shall comply with all of the following conditions:",
     "(1) The statement of transfer shall be subscribed under penalty of perjury.",
     "(2) The statement of transfer shall identify all of the following:",
     "(A) The separate account to which or from which the real property was transferred.",
     "(B) The parties to the transfer.",
     "(C) The date of transfer and the amount, if any, of consideration given with respect to the transfer, whether paid in the form of money or otherwise.",
     "(D) The name and address of a contact person for any questions with respect to the separate account.",
     "(E) Any other information with respect to the transfer as prescribed by the State Board of Equalization, after consultation with the California Assessor’s Association.",
     "(3) The statement of transfer shall not be required to include any information that is not relevant to the assessment function.",
     "(4) The statement of transfer shall be signed by either an officer of the filing life insurance company, or by an employee or agent of that insurance company who has been designated in writing by the company’s board of directors to sign the statement of transfer on the company’s behalf.",
     "(5) The statement of transfer shall be filed with the assessor either in person or through the United States mail, properly addressed with the postage prepaid.",
     "(c) Any life insurance company required by subdivision (a) to file a statement of transfer that fails to file that statement within 45 days from the date of the subject transfer of real property shall be subject to a penalty of one thousand dollars ($1,000), in addition to any other penalty prescribed by law."]
  -- CA:480.8@RTC480.8.20074502
  | .unrecordedUnits =>
    ["(a) (1) For purposes of complying with the change in ownership provisions of Section 65.1 and subdivision (i) of Section 61, upon a written request of the county assessor, the owners of a cooperative housing corporation, community apartment project, condominium, planned unit development, or other residential subdivision complex with common areas or facilities in which units or lots are transferred without the use of recorded deeds, shall file an ownership report on or before the first February 1 that follows an assessor request, and on or before each February 1 thereafter. The ownership report shall include all of the following information:",
     "(A) The full name and mailing address of each owner, stockholder, or holder of an ownership interest in the property and a copy of the stock certificate, or other document that evidences an interest in the unit or lot. Copies of stock certificates and other documents evidencing an interest in an individual unit or lot that were provided to the county assessor in a previous ownership report are not required to be provided in subsequent ownership reports.",
     "(B) The situs address, including the number, of each unit or lot.",
     "(C) The date that an ownership interest in the property was acquired and the acquisition price of that interest.",
     "(2) The ownership report described in paragraph (1) applies to units or lots of residential property for which the individual units or lots consist of dwellings that could be eligible for homeowners’ exemption if occupied as a principal place of residence.",
     "(b) (1) If the ownership report request described in subdivision (a) is not complied with, the assessor may send a change in ownership statement to every owner, tenant-shareholder, or occupant of each individual unit or lot. If the assessor sends a change in ownership statement pursuant to this paragraph, a notice shall be included with that statement informing occupants who do not have an ownership interest in the unit or lot to forward the statement to the owner or shareholder of the unit or lot.",
     "(2) Failure to file the change in ownership statement described in paragraph (1) shall result in the penalty described in subdivision (a) of Section 482 for each individual unit or lot whose owner or shareholder fails to independently file the change in ownership statement."]
  -- CA:481@RTC481.19852003
  | .notPublic =>
    ["All information requested by the assessor or the board pursuant to this article or furnished in the change in ownership statement shall be held secret by the assessor and the board. All information furnished in either the preliminary change in ownership statement or the change in ownership statement shall be held secret by those authorized by law to receive or have access to this information. These statements are not public documents and are not open to inspection, except as provided in Section 408."]
  -- CA:484@RTC484.1979242
  | .askDirectly =>
    ["With the exception of the penalty provision of Section 463, the provisions of Article 2 (commencing with Section 441) shall be available to the assessor for the purposes of securing change in ownership information required for assessment purposes."]
  -- CA:485@RTC485.1981714399
  | .informationMissing =>
    ["If, after written request by the assessor, any person fails to comply with any provision of law for furnishing information required by Section 480, the assessor, based upon information in his possession, shall estimate the value of the property and, based upon this estimate, promptly assess the property."]
  -- CA:487@RTC487.19959333
  | .approvedLife =>
    ["Any life insurance company that completes a real property transaction for which approval was obtained from the Insurance Commissioner pursuant to Section 10506 of the Insurance Code shall, upon completing that transaction, file with the assessor of the county in which the real property is located a certified copy of the application that the insurance company filed with the Insurance Commissioner with respect to the transaction."]
  -- CA:482@RTC482.20154547
  | .statementPenalty =>
    ["(a) (1) If a person or legal entity required to file a statement described in Section 480 fails to do so within 90 days from the date a written request is mailed by the assessor, a penalty of either: (A) one hundred dollars ($100), or (B) 10 percent of the taxes applicable to the new base year value reflecting the change in ownership of the real property, manufactured home, or floating home, whichever is greater, but not to exceed five thousand dollars ($5,000) if the property is eligible for the homeowners’ exemption or twenty thousand dollars ($20,000) if the property is not eligible for the homeowners’ exemption if the failure to file was not willful, shall, except as otherwise provided in this section, be added to the assessment made on the roll. The penalty shall apply for failure to file a complete change in ownership statement notwithstanding the fact that the assessor determines that no change in ownership has occurred as defined in Chapter 2 (commencing with Section 60) of Part 0.5. The penalty may also be applied if after a request the transferee files an incomplete statement and does not supply the missing information upon a second request.",
     "(2) The assessor shall mail the written request specified in paragraph (1) to the mailing address of the transferee as provided by subdivision (f).",
     "(b) If a person or legal entity required to file a statement described in Section 480.1 or 480.2 fails to do so within 90 days from the earlier of (1) the date of the change in control or the change in ownership of the corporation, partnership, limited liability company, or other legal entity, or (2) the date of a written request by the State Board of Equalization, a penalty of 10 percent of the taxes applicable to the new base year value reflecting the change in control or change in ownership of the real property owned by the corporation, partnership, or legal entity, or 10 percent of the current year’s taxes on that property if no change in control or change in ownership occurred, shall be added by the county assessor to the assessment made on the roll. The penalty shall apply for failure to file a complete statement with the board notwithstanding the fact that the board determines that no change in control or change in ownership has occurred as defined in subdivision (c) or (d) of Section 64. The penalty may also be applied if after a request the person or legal entity files an incomplete statement and does not supply the missing information upon that second request to complete the statement. That penalty shall be in lieu of the penalty provisions of subdivision (a).",
     "(c) The penalty for failure to file a timely statement pursuant to Sections 480, 480.1, and 480.2 for any one transfer may be imposed only one time, even though the assessor may initiate a request as often as he or she deems necessary.",
     "(d) The penalty shall be added to the roll in the same manner as a special assessment and treated, collected, and subject to the same penalties for the delinquency as all other taxes on the roll in which it is entered.",
     "(1) When the transfer to be reported under this section is of a portion of a property or parcel appearing on the roll during the fiscal year in which the 90-day period expires, the current year’s taxes shall be prorated so the penalty will be computed on the proportion of property which has transferred.",
     "(2) Any penalty added to the roll pursuant to this section between January 1 and June 30 may be entered either on the unsecured roll or the roll being prepared. After January 1, the penalty may be added to the current roll only with the approval of the tax collector.",
     "(3) If the property is transferred or conveyed to a bona fide purchaser for value or becomes subject to a lien of a bona fide encumbrancer for value after the transfer of ownership resulting in the imposition of the penalty and before the enrollment of the penalty, the penalty shall be entered on the unsecured roll in the name of the transferee whose failure to file the change in ownership statement resulted in the imposition of the penalty.",
     "(e) When a penalty imposed pursuant to this section is entered on the unsecured roll, the tax collector may immediately file a certificate authorized by Section 2191.3.",
     "(f) Notice of any penalty added to either the secured or unsecured roll pursuant to this section, which shall identify the parcel or parcels for which the penalty is assessed, and the written request to file a statement specified in subdivision (a), which shall identify the real property, manufactured home, or floating home for which the statement is required to be filed, shall be mailed by the assessor to the transferee at his or her address contained in any recorded instrument or document evidencing a transfer of an interest in real property, manufactured home, or floating home or the address specified for mailing tax information contained in the preliminary change in ownership report. If the transferee has subsequently notified the assessor of a change in address for mailing tax information, the assessor shall mail the notice of any penalty, or the written request to file a statement specified in subdivision (a), to this address. If there is no address specified for mailing tax information on either the recorded instrument, the document evidencing a transfer of an interest in real property, manufactured home, or floating home or on the filed preliminary change in ownership report, and the transferee has not provided an address for purposes of mailing tax information, the assessor shall mail the notice of any penalty, or the written request to file a statement specified in subdivision (a), to the transferee at any address reasonably known to the assessor."]
  -- CA:482.1@RTC482.1.1981114112
  | .successorPenalty =>
    ["If there is a failure to file a change in ownership statement within the time required by subdivision (b) of Section 480, the successor in interest to the decedent’s property shall be subject to the applicable penalty provided in Section 482."]
  -- CA:483@RTC483.20155012
  | .appealPenalty =>
    ["(a) If the assessee establishes to the satisfaction of the county board of equalization or the assessment appeals board that the failure to file the change in ownership statement within the time required by subdivision (a) of Section 482 was due to reasonable cause and circumstances beyond the assessee’s control, and occurred notwithstanding the exercise of ordinary care in the absence of willful neglect, and has filed the statement with the assessor, the county board of equalization or the assessment appeals board may order the penalty abated, provided the assessee has filed with the county board of equalization or the assessment appeals board a written application for abatement of the penalty no later than 60 days after the date on which the assessee was notified of the penalty.",
     "If the penalty is abated it shall be canceled or refunded in the same manner as an amount of tax erroneously charged or collected.",
     "(b) The provisions of subdivision (a) shall not apply in any county in which the board of supervisors adopts a resolution to that effect. In that county the penalty provided for in subdivision (a) of Section 482 shall be abated if the assessee files the change of ownership statement with the assessor no later than 60 days after the date on which the assessee was notified of the penalty.",
     "If the penalty is abated it shall be canceled or refunded in the same manner as an amount of tax erroneously charged or collected.",
     "(c) (1) If a person or legal entity establishes to the satisfaction of the county board of equalization or the assessment appeals board that the failure to file the change in ownership statement within the time required by subdivision (b) of Section 482 was due to reasonable cause and circumstances beyond the assessee’s control, and occurred notwithstanding the exercise of ordinary care in the absence of willful neglect, and has filed the statement with the State Board of Equalization, the county board of equalization or the assessment appeals board may order the penalty be abated, provided the person or legal entity has filed with the county board of equalization or the assessment appeals board a written application for abatement of the penalty no later than 60 days after the date on which the person or legal entity was notified of the penalty by the assessor.",
     "(2) If a written request to file a change in ownership statement, including a written request to file a complete change in ownership statement, is mailed by the State Board of Equalization to a person or legal entity as specified in subdivision (b) of Section 482, and the assessor determines that the written request was based on erroneous information in the possession of the board provided by any person or entity, including, but not limited to, the Franchise Tax Board, a county assessor, or board staff, the assessor shall abate the penalty if the person or legal entity required to comply with the written request notifies both the board and the county assessor responsible for assessing the penalty of the error no later than 60 days after the date on which the person or legal entity is notified of the penalty.",
     "(3) If the penalty is abated, it shall be canceled or refunded in the same manner as an amount of tax erroneously charged or collected."]
  -- CA:62.1@RTC62.1.20233121
  | .residentPark =>
    ["(a) Change in ownership shall not include the following:",
     "(1) Any transfer, on or after January 1, 1985, of a mobilehome park to a nonprofit corporation, stock cooperative corporation, limited equity stock cooperative, or other entity formed by the tenants of a mobilehome park, for the purpose of purchasing the mobilehome park, provided that, with respect to any transfer of a mobilehome park on or after January 1, 1989, subject to this paragraph, the individual tenants who were renting at least 51 percent of the spaces in the mobilehome park prior to the transfer participate in the transaction through the ownership of an aggregate of at least 51 percent of the voting stock of, or other ownership or membership interests in, the entity which acquires the park. If, on or after January 1, 1998, a park is acquired by an entity that did not attain an initial tenant participation level of at least 51 percent on the date of the transfer, the entity shall have up to one year after the date of the transfer to attain a tenant participation level of at least 51 percent. If an individual tenant notifies the county assessor of the intention to comply with the conditions set forth in the preceding sentence, the mobilehome park may not be reappraised by the assessor during that period. However, if a tenant participation level of at least 51 percent is not attained within the one-year period, the county assessor shall thereafter levy escape assessments for the mobilehome park transfer.",
     "(2) Any transfer or transfers on or after January 1, 1985, of rental spaces in a mobilehome park to the individual tenants of the rental spaces, provided that (1) at least 51 percent of the rental spaces are purchased by individual tenants renting their spaces prior to purchase, and (2) the individual tenants of these spaces form, within one year after the first purchase of a rental space by an individual tenant, a resident organization as described in subdivision (l) of Section 50781 of the Health and Safety Code, to operate and maintain the park. If, on or after January 1, 1985, an individual tenant or tenants notify the county assessor of the intention to comply with the conditions set forth in the preceding sentence, any mobilehome park rental space that is purchased by an individual tenant in that mobilehome park during that period shall not be reappraised by the assessor. However, if all of the conditions set forth in the first sentence of this paragraph are not satisfied, the county assessor shall thereafter levy escape assessments for the spaces so transferred. This paragraph shall apply only to those rental mobilehome parks that have been in operation for five years or more.",
     "(b) (1) If the transfer of a mobilehome park has been excluded from a change in ownership pursuant to paragraph (1) of subdivision (a) and the park has not been converted to condominium, stock cooperative ownership, or limited equity cooperative ownership, any transfer on or after January 1, 1989, of shares of the voting stock of, or other ownership or membership interests in, the entity that acquired the park in accordance with paragraph (1) of subdivision (a) shall be a change in ownership of a pro rata portion of the real property of the park unless the transfer is for the purpose of converting the park to condominium, stock cooperative ownership, or limited equity cooperative ownership or is excluded from change in ownership by Section 62, 63, 63.1, or 63.2.",
     "(2) For the purposes of this subdivision, “pro rata portion of the real property” means the total real property of the mobilehome park multiplied by a fraction consisting of the number of shares of voting stock, or other ownership or membership interests, transferred divided by the total number of outstanding issued or unissued shares of voting stock of, or other ownership or membership interests in, the entity that acquired the park in accordance with paragraph (1) of subdivision (a).",
     "(3) Any pro rata portion or portions of real property that changed ownership pursuant to this subdivision may be separately assessed as provided in Section 2188.10.",
     "(4) (A) Notwithstanding any other provision of law, after an exclusion under subdivision (a), the assessor may not levy any escape or supplemental assessment with respect to any change in ownership of a pro rata portion of the real property of the mobilehome park that occurred between January 1, 1989, and January 1, 2002, and for which the assessor did not, prior to January 1, 2000, levy any assessments. However, commencing with the January 1, 2002, lien date, the assessor shall correct the base year value of the pro rata portion of the real property of the park to properly reflect these changes in ownership. A mobilehome park shall provide information requested by the assessor that is necessary to correct the base year value of the property for purposes of this paragraph.",
     "(B) When an assessor corrects the base year value of the real property of the park pursuant to subparagraph (A), the assessor shall notify parks that residents may be eligible for property tax assistance programs offered by either the Controller or the Franchise Tax Board for senior citizens, or blind or disabled persons.",
     "(C) Any outstanding taxes that were levied between January 1, 2000, and January 1, 2002, as a result of a pro rata change in ownership as described in subparagraph (A) shall be canceled. However, there shall be no refund of taxes, as so levied, that were paid prior to January 1, 2002.",
     "(5) A mobilehome park that does not utilize recorded deeds to transfer ownership interest in the spaces or lots shall file, by February 1 of each year, a report with the county assessor’s office containing all of the following information:",
     "(A) The full name and mailing address of each owner, stockholder, or holder of an ownership interest in the mobilehome park.",
     "(B) The situs address, including space number, of each unit.",
     "(C) The date that the ownership interest was acquired.",
     "(D) If the unit is a manufactured home, the Department of Housing and Community Development decal number or serial number, or both, and whether the manufactured home is subject to the vehicle license fee or the local property tax.",
     "(6) Within 30 days of a change in ownership, the new resident owner or other purchaser or transferee of a manufactured home within a mobilehome park that does not utilize recorded deeds to transfer ownership interest in the spaces or lots shall file a change in ownership statement described in either Section 480 or 480.2.",
     "(7) Failure to comply with the reporting requirement described in paragraph (5) shall result in a penalty pursuant to Section 482.",
     "(c) It is the intent of the Legislature that, in order to facilitate affordable conversions of mobilehome parks to tenant ownership, paragraph (1) of subdivision (a) apply to all bona fide transfers of rental mobilehome parks to tenant ownership, including, but not limited to, those parks converted to tenant ownership as a nonprofit corporation made on or after January 1, 1985."]
  -- CA:62.2@RTC62.2.20027753
  | .sequenceOfSales =>
    ["(a) (1) Subject to paragraph (2), change in ownership shall not include any transfer on or after January 1, 1989, of a mobilehome park to a nonprofit corporation, stock cooperative corporation, tenant-in-common ownership group, or any other entity, including a governmental entity, if, within 18 months after the transfer, the mobilehome park is transferred by that corporation or other entity, including a governmental entity, to a nonprofit corporation, stock cooperative corporation, or other entity formed by the tenants of the mobilehome park in a transaction that is excluded from change in ownership by paragraph (1) of subdivision (a) of Section 62.1, or at least 51 percent of the mobilehome park rental spaces are transferred to the individual tenants of those spaces in a transaction excluded from change in ownership by paragraph (2) subdivision (a) of Section 62.1.",
     "(2) (A) Any mobilehome park that was initially transferred on or after January 1, 1993, to a nonprofit corporation, stock cooperative corporation, tenant-in-common ownership group, or any other entity, including a governmental entity, that is subsequently transferred within 36 months of that initial transfer as provided in paragraph (1), shall qualify for the exclusion from change in ownership pursuant to this subdivision. In applying the 36-month limit specified in the preceding sentence to the subsequent transfer to an individual tenant, as provided in paragraph (1), of a rental space in a mobilehome park that was initially transferred on or after January 1, 1995, to a nonprofit corporation, stock cooperative corporation, tenant-in-common ownership group, or any other entity, the execution of a purchase contract and the opening of a bona fide purchase escrow with a licensed escrow agent shall be deemed to transfer the rental space in compliance with that 36-month limit, provided that both of the following conditions are met:",
     "(i) The escrow is opened prior to the expiration of the 36-month time period.",
     "(ii) The escrow closes on a date no later than six months after the end of the 36-month time period.",
     "(B) A mobilehome park located within a disaster area that was initially transferred on or after October 1, 1991, and before October 31, 1991, to a nonprofit corporation, stock cooperative corporation, or other entity, that is subsequently transferred within 76 months of that initial transfer as provided in paragraph (1), shall qualify for the exclusion from change in ownership pursuant to this subdivision. For purposes of the preceding sentence, “mobilehome park located within a disaster area” means a mobilehome park that is located in the County of Los Angeles in an area for which both of the following apply:",
     "(i) The Governor, as a result of the January 17, 1994, Northridge earthquake, has declared the area to be in a state of disaster and certified the area’s need for assistance.",
     "(ii) The President of the United States has, pursuant to federal law, determined the area to be in a state of major disaster.",
     "The exclusion from change in ownership pursuant to this subdivision of a mobilehome park located within a disaster area shall be effective commencing with the 1995–96 fiscal year, and shall not require any affected county to refund any amount of property tax levied with respect to a mobilehome park for the period from October 1, 1991, to June 30, 1995, inclusive.",
     "(b) With respect to any transfer of any mobilehome park on or after January 1, 1989, subject to this section, the individual tenants who are renting at least a majority of the spaces in the mobilehome park prior to the transfer to the entity formed by the tenants for the acquisition of the park shall participate in the transaction through the ownership of an aggregate of at least a majority of voting stock of, or other ownership or membership interest in, that entity.",
     "(c) This section shall not apply if any fees charged the mobilehome park tenants in connection with either the first or second transfer exceed 15 percent of the total consideration paid for the mobilehome park in the first transfer, plus any accrued interest and taxes.",
     "(d) If the assessor is notified in writing at the time the transferee files the change in ownership statement that the transferee intends to qualify the transfer under this section, the mobilehome park shall not be reappraised pending satisfaction of the relevant conditions set forth in this section for exclusion from change in ownership. If the transferee fails to satisfy those conditions, the assessor shall reappraise the mobilehome park and levy escape assessments or supplemental assessments, as appropriate. For escape or supplemental assessments levied pursuant to the preceding sentence with respect to a mobilehome park located within a disaster area, both of the following conditions shall apply:",
     "(1) The limitations period shall be that period specified in either subdivision (b) of Section 532 or subdivision (d) of Section 75.11, as applicable.",
     "(2) For purposes of applying the limitations periods specified in paragraph (1), the expiration date of the 76-month period specified in subdivision (a) shall be deemed to be the date upon which the initial transfer of the mobilehome park was reported to the assessor."]
  -- CA:62.5@RTC62.5.20233122
  | .residentMarina =>
    ["(a) Notwithstanding any provision of this chapter, a change in ownership shall not include a transfer of a floating home marina to a nonprofit corporation, stock cooperative corporation, limited equity stock cooperative, or other entity formed by the tenants of a floating home marina for the purpose of purchasing the floating home marina, provided that the individual tenants who were renting at least 51 percent of the berths in the floating home marina prior to the transfer participate in the transaction through the ownership of an aggregate of at least 51 percent of the voting stock of, or other ownership or membership interests in, the entity that acquires the floating home marina.",
     "(b) (1) If the transfer of a floating home marina has been excluded from a change in ownership pursuant to subdivision (a) and the floating home marina has not been converted to condominium, stock cooperative ownership, or limited equity cooperative ownership, any transfer of shares of the voting stock of, or other ownership or membership interests in, the entity that acquired the floating home marina in accordance with subdivision (a) shall be a change in ownership of a pro rata portion of the real property of the floating home marina, unless the transfer is for the purpose of converting the floating home marina to condominium, stock cooperative ownership, or limited equity cooperative ownership, or is excluded from change in ownership by Section 62, 63, 63.1, or 63.2.",
     "(2) A floating home marina that does not utilize recorded deeds to transfer ownership interest in the berths shall file, by February 1 of each year, a report with the county assessor’s office containing all of the following information:",
     "(A) The full name and mailing address of each owner, stock holder, or holder of an ownership interest in the floating home marina.",
     "(B) The situs address, including berth number and dock, of each unit.",
     "(C) The date the ownership interest was acquired.",
     "(D) The Department of Housing and Community Development decal number or serial number, or both.",
     "(3) Within 30 days of a change in ownership, the new resident owner or other purchaser or transferee of a floating home within a floating home marina that does not utilize recorded deeds to transfer ownership interest in the berths, shall file a change in ownership statement described in either Section 480 or 480.2.",
     "(c) For purposes of this section, both of the following shall apply:",
     "(1) “Floating home marina” has the same meaning as defined in Section 800.4 of the Civil Code.",
     "(2) “Pro rata portion of the real property” means the total real property of the floating home marina multiplied by a fraction consisting of the number of shares of voting stock, or other ownership or membership interests, transferred divided by the total number of outstanding issued or unissued shares of voting stock of, or other ownership or membership interests in, the entity that acquired the floating home marina in accordance with subdivision (a)."]
  -- CA:63.1@RTC63.1.20255391
  | .nonresidence =>
    ["(a) Notwithstanding any other provision of this chapter, a change in ownership shall not include the following purchases or transfers for which a claim is filed pursuant to this section:",
     "(1) (A) The purchase or transfer of real property which is the principal residence of an eligible transferor in the case of a purchase or transfer between parents and their children.",
     "(B) A purchase or transfer of a principal residence from a foster child to the child’s biological parent shall not be excluded under subparagraph (A) if the transferor child received that principal residence, or interest therein, from a foster parent through a purchase or transfer that was excluded under subparagraph (A).",
     "(2) The purchase or transfer of the first one million dollars ($1,000,000) of full cash value of all other real property of an eligible transferor in the case of a purchase or transfer between parents and their children.",
     "(3) (A) Subject to subparagraph (B), the purchase or transfer of real property described in paragraphs (1) and (2) of subdivision (a) occurring on or after March 27, 1996, between grandparents and their grandchild or grandchildren, if all of the parents of that grandchild or those grandchildren, who qualify as the children of the grandparents, are deceased as of the date of purchase or transfer. Notwithstanding any other provision of law, for the lien date for the 2006–07 fiscal year and each fiscal year thereafter, in determining whether “all of the parents of that grandchild or those grandchildren, who qualify as the children of the grandparents, are deceased as of the date of purchase or transfer,” a son-in-law or daughter-in-law of the grandparent that is a stepparent to the grandchild need not be deceased on the date of the transfer.",
     "(B) A purchase or transfer of a principal residence shall not be excluded pursuant to subparagraph (A) if the transferee grandchild or grandchildren also received a principal residence, or interest therein, through another purchase or transfer that was excludable pursuant to paragraph (1) of subdivision (a). The full cash value of any real property, other than a principal residence, that was transferred to the grandchild or grandchildren pursuant to a purchase or transfer that was excludable pursuant to paragraph (2) of subdivision (a) and the full cash value of a principal residence that fails to qualify for exclusion as a result of the preceding sentence shall be included in applying, for purposes of paragraph (2) of subdivision (a), the one million dollar ($1,000,000) full cash value limit specified in paragraph (2) of subdivision (a).",
     "(b) (1) For purposes of paragraph (1) of subdivision (a), “principal residence” means a dwelling that is eligible for a homeowners’ exemption or a disabled veterans’ exemption as a result of the transferor’s ownership and occupation of the dwelling. “Principal residence” includes only that portion of the land underlying the residence that consists of an area of reasonable size that is used as a site for the residence.",
     "(2) For purposes of paragraph (2) of subdivision (a), the one-million-dollar ($1,000,000) exclusion shall apply separately to each eligible transferor with respect to all purchases by and transfers to eligible transferees on and after November 6, 1986, of real property, other than the principal residence, of that eligible transferor. The exclusion shall not apply to any property in which the eligible transferor’s interest was received through a transfer, or transfers, excluded from change in ownership by the provisions of either subdivision (f) of Section 62 or subdivision (b) of Section 65, unless the transferor qualifies as an original transferor under subdivision (b) of Section 65. In the case of any purchase or transfer subject to this paragraph involving two or more eligible transferors, the transferors may elect to combine their separate one-million-dollar ($1,000,000) exclusions and, upon making that election, the combined amount of their separate exclusions shall apply to any property jointly sold or transferred by the electing transferors, provided that in no case shall the amount of full cash value of real property of any one eligible transferor excluded under this election exceed the amount of the transferor’s separate unused exclusion on the date of the joint sale or transfer.",
     "(c) As used in this section:",
     "(1) “Purchase or transfer between parents and their children” means either a transfer from a parent or parents to a child or children of the parent or parents or a transfer from a child or children to a parent or parents of the child or children. For purposes of this section, the date of any transfer between parents and their children under a will or intestate succession shall be the date of the decedent’s death, if the decedent died on or after November 6, 1986.",
     "(2) “Purchase or transfer of real property between grandparents and their grandchild or grandchildren” means a purchase or transfer on or after March 27, 1996, from a grandparent or grandparents to a grandchild or grandchildren if all of the parents of that grandchild or those grandchildren who qualify as the children of the grandparents are deceased as of the date of the transfer. For purposes of this section, the date of any transfer between grandparents and their grandchildren under a will or by intestate succession shall be the date of the decedent’s death. Notwithstanding any other provision of law, for the lien date for the 2006–07 fiscal year and each fiscal year thereafter, in determining whether “all of the parents of that grandchild or those grandchildren, who qualify as the children of the grandparents, are deceased as of the date of purchase or transfer,” a son-in-law or daughter-in-law of the grandparent that is a stepparent to the grandchild need not be deceased on the date of the transfer.",
     "(3) “Children” means any of the following:",
     "(A) Any child born of the parent or parents, except a child, as defined in subparagraph (D), who has been adopted by another person or persons.",
     "(B) Any stepchild of the parent or parents and the spouse of that stepchild while the relationship of stepparent and stepchild exists. For purposes of this paragraph, the relationship of stepparent and stepchild shall be deemed to exist until the marriage on which the relationship is based is terminated by divorce, or, if the relationship is terminated by death, until the remarriage of the surviving stepparent.",
     "(C) Any son-in-law or daughter-in-law of the parent or parents. For the purposes of this paragraph, the relationship of parent and son-in-law or daughter-in-law shall be deemed to exist until the marriage on which the relationship is based is terminated by divorce, or, if the relationship is terminated by death, until the remarriage of the surviving son-in-law or daughter-in-law.",
     "(D) Any child adopted by the parent or parents pursuant to statute, other than an individual adopted after reaching 18 years of age.",
     "(E) Any foster child of a state-licensed foster parent, if that child was not, because of a legal barrier, adopted by the foster parent or foster parents before the child aged out of the foster care system. For purposes of this paragraph, the relationship between a foster child and foster parent shall be deemed to exist until terminated by death. However, for purposes of a transfer that occurs on the date of death, the relationship shall be deemed to exist on the date of death.",
     "(4) “Grandchild” or “grandchildren” means any child or children of the child or children of the grandparent or grandparents.",
     "(5) “Full cash value” means full cash value, as defined in Section 2 of Article XIIIA of the California Constitution and Section 110.1, with any adjustments authorized by those sections, and the full value of any new construction in progress, determined as of the date immediately prior to the date of a purchase by or transfer to an eligible transferee of real property subject to this section.",
     "(6) “Eligible transferor” means a grandparent, parent, or child of an eligible transferee.",
     "(7) “Eligible transferee” means a parent, child, or grandchild of an eligible transferor.",
     "(8) “Real property” means real property as defined in Section 104. Real property does not include any interest in a legal entity. For purposes of this section, real property includes any of the following:",
     "(A) An interest in a unit or lot within a cooperative housing corporation, as defined in subdivision (i) of Section 61.",
     "(B) A pro rata ownership interest in a mobilehome park, as defined in subdivision (b) of Section 62.1.",
     "(C) A pro rata ownership in a floating home marina, as defined in subdivision (c) of Section 62.5.",
     "(9) “Transfer” includes, and is not limited to, any transfer of the present beneficial ownership of property from an eligible transferor to an eligible transferee through the medium of an inter vivos or testamentary trust.",
     "(10) “Social security number” also includes a taxpayer identification number issued by the Internal Revenue Service in the case in which the taxpayer is a foreign national who cannot obtain a social security number.",
     "(d) (1) The exclusions provided for in subdivision (a) shall not be allowed unless the eligible transferee, the transferee’s legal representative, the trustee of the transferee’s trust, or the executor or administrator of the transferee’s estate files a claim with the assessor for the exclusion sought and furnishes to the assessor each of the following:",
     "(A) A written certification by the transferee, the transferee’s legal representative, the trustee of the transferee’s trust, or the executor or administrator of the transferee’s estate, signed and made under penalty of perjury that the transferee is a parent, child, or grandchild of the transferor and that the transferor is the parent, child, or grandparent of the transferee. In the case of a grandparent-grandchild transfer, the written certification shall also include a certification that all the parents of the grandchild or grandchildren who qualify as children of the grandparents were deceased as of the date of the purchase or transfer and that the grandchild or grandchildren did or did not receive a principal residence excludable under paragraph (1) of subdivision (a) from the deceased parents, and that the grandchild or grandchildren did or did not receive real property other than a principal residence excludable under paragraph (2) of subdivision (a) from the deceased parents. The claimant shall provide legal substantiation of any matter certified pursuant to this subparagraph at the request of the county assessor.",
     "(B) A written certification by the transferor, the transferor’s legal representative, the trustee of the transferor’s trust, or the executor or administrator of the transferor’s estate, signed and made under penalty of perjury that the transferor is a grandparent, parent, or child of the transferee and that the transferor is seeking the exclusion under this section and will not file a claim to transfer the base year value of the property under Section 69.5.",
     "(C) A written certification shall also include either or both of the following:",
     "(i) If the purchase or transfer of real property includes the purchase or transfer of residential real property, a certification that the residential real property is or is not the transferor’s principal residence.",
     "(ii) If the purchase or transfer of real property includes the purchase or transfer of real property other than the transferor’s principal residence, a certification that other real property of the transferor that is subject to this section has or has not been previously sold or transferred to an eligible transferee, the total amount of full cash value, as defined in subdivision (c), of any real property subject to this section that has been previously sold or transferred by that transferor to eligible transferees, the location of that real property, the social security number of each eligible transferor, and the names of the eligible transferees of that property.",
     "(D) If there are multiple transferees, the certification and signature may be made by any one of the transferees, if both of the following conditions are met:",
     "(i) The transferee has actual knowledge that, and the certification signed by the transferee states that, all of the transferees are eligible transferees within the meaning of this section.",
     "(ii) The certification is signed by the transferee as a true statement made under penalty of perjury.",
     "(E) In the case of a transfer between a foster parent and foster child, the claim filed with the assessor shall include a certified copy of the court decision regarding the foster child status of the individual and a certified statement from the appropriate county agency stating that the foster child was not, because of a legal barrier, adopted by the foster parent or foster parents. Upon a request by the county assessor, the claimant also shall provide to the assessor legal substantiation of any matter certified under this subparagraph.",
     "(2) If the full cash value of the real property purchased by or transferred to the transferee exceeds the permissible exclusion of the transferor or the combined permissible exclusion of the transferors, in the case of a purchase or transfer from two or more joint transferors, taking into account any previous purchases by or transfers to an eligible transferee from the same transferor or transferors, the transferee shall specify in their claim the amount and the allocation of the exclusion they are seeking. Within any appraisal unit, as determined in accordance with subdivision (d) of Section 51 by the assessor of the county in which the real property is located, the exclusion shall be applied only on a pro rata basis, however, and shall not be applied to a selected portion or portions of the appraisal unit.",
     "(e) (1) The State Board of Equalization shall design the form for claiming eligibility. Except as provided in paragraph (3), any claim under this section shall be filed:",
     "(A) For transfers of real property between parents and their children occurring prior to September 30, 1990, within three years after the date of the purchase or transfer of real property for which the claim is filed.",
     "(B) For transfers of real property between parents and their children occurring on or after September 30, 1990, and for the purchase or transfer of real property between grandparents and their grandchildren occurring on or after March 27, 1996, within three years after the date of the purchase or transfer of real property for which the claim is filed, or prior to transfer of the real property to a third party, whichever is earlier.",
     "(C) Notwithstanding subparagraphs (A) and (B), a claim shall be deemed to be timely filed if it is filed within six months after the date of mailing of a notice of supplemental or escape assessment, issued as a result of the purchase or transfer of real property for which the claim is filed.",
     "(2) (A) Notwithstanding subparagraph (C) of paragraph (1), and subject to subparagraph (B) of this paragraph, a claim shall be deemed to be timely filed within three years after the date of mailing of a notice of supplemental or escape assessment, issued as a result of transfer of real property for which the claim is filed, when all of the following apply:",
     "(i) The assessor reassesses the property, pursuant to Section 170, as a result of that property being damaged or destroyed by the 2025 Palisades Fire, Eaton Fire, Hurst Fire, Lidia Fire, Sunset Fire, or Woodley Fire, for which the Governor proclaimed a state of emergency.",
     "(ii) The assessor issued a supplemental or escape assessment on or after the date of the state of emergency described in paragraph (A) as a result of a purchase or transfer of the real property for which the claim is filed that occurred before the date of the fire, and for which no instrument evidencing a change in ownership of the real property was recorded.",
     "(iii) The transferee acquires ownership of the property, including, but not limited to, pursuant to Chapter 4 (commencing with Section 13600) of Part 2 of Division 8 of the Probate Code, on or after the date of the state of emergency described in paragraph (A).",
     "(B) This paragraph shall only apply to claims filed before January 1, 2031.",
     "(3) In the case in which the real property subject to purchase or transfer has not been transferred to a third party, a claim for exclusion under this section that is filed subsequent to the expiration of the filing periods set forth in paragraph (1) shall be considered by the assessor, subject to all of the following conditions:",
     "(A) Any exclusion granted pursuant to that claim shall apply commencing with the lien date of the assessment year in which the claim is filed.",
     "(B) Under any exclusion granted pursuant to that claim, the adjusted full cash value of the subject real property in the assessment year described in subparagraph (A) shall be the adjusted base year value of the subject real property in the assessment year in which the excluded purchase or transfer took place, factored to the assessment year described in subparagraph (A) for both of the following:",
     "(i) Inflation as annually determined in accordance with paragraph (1) of subdivision (a) of Section 51.",
     "(ii) Any subsequent new construction occurring with respect to the subject real property.",
     "(4) (A) Unless otherwise expressly provided, the provisions of this subdivision shall apply to any purchase or transfer of real property that occurred on or after November 6, 1986.",
     "(B) Paragraph (2) shall apply to purchases or transfers between parents and their children that occurred on or after November 6, 1986, and to purchases or transfers between grandparents and their grandchildren that occurred on or after March 27, 1996.",
     "(5) For purposes of this subdivision, a transfer of real property to a parent or child of the transferor shall not be considered a transfer to a third party.",
     "(f) The assessor may report quarterly to the State Board of Equalization all purchases or transfers, other than purchases or transfers involving a principal residence, for which a claim for exclusion is made pursuant to subdivision (d). Each report shall contain the assessor’s parcel number for each parcel for which the exclusion is claimed, the amount of each exclusion claimed, the social security number of each eligible transferor, and any other information the board may require in order to monitor the one-million-dollar ($1,000,000) limitation in paragraph (2) of subdivision (a). In recognition of the state and local interests served by the action made optional in this subdivision, the Legislature encourages the assessor to continue taking the action formerly mandated by this subdivision.",
     "(g) This section shall apply to both voluntary transfers and transfers resulting from a court order or judicial decree. Nothing in this subdivision shall be construed as conflicting with paragraph (1) of subdivision (c) or the general principle that transfers by reason of death occur at the time of death.",
     "(h) (1) Except as provided in paragraph (2), this section shall apply to purchases and transfers of real property completed on or after November 6, 1986, and shall not be effective for any change in ownership, including a change in ownership arising on the date of a decedent’s death, that occurred prior to that date.",
     "(2) This section shall apply to purchases or transfers of real property between grandparents and their grandchildren occurring on or after March 27, 1996, and, with respect to purchases or transfers of real property between grandparents and their grandchildren, shall not be effective for any change in ownership, including a change in ownership arising on the date of a decedent’s death, that occurred prior to that date.",
     "(i) A claim filed under this section is not a public document and is not subject to public inspection, except that a claim shall be available for inspection by the transferee and the transferor or their respective spouse, the transferee’s legal representative, the transferor’s legal representative, the trustee of the transferee’s trust, the trustee of the transferor’s trust, and the executor or administrator of the transferee’s or transferor’s estate.",
     "(j) (1) If the assessor notifies the transferee in writing of potential eligibility for exclusion from change in ownership under this section, a certified claim for exclusion shall be filed with the assessor within 45 days of the date of the notice of potential eligibility. If a certified claim for exclusion is not filed within 45 days, the assessor may send a second notice of potential eligibility for exclusion, notifying the transferee that a certified claim for exclusion has not been received and that reassessment of the property will commence unless a certified claim for exclusion is filed within 60 days of the date of the second notice of potential eligibility. The second notice of potential eligibility shall indicate whether a certified claim for exclusion that is not filed within 60 days will be subject to a processing fee as provided in paragraph (2).",
     "(2) If a certified claim for exclusion is not filed within 60 days of the date of the second notice of potential eligibility and an eligible transferee subsequently files a claim and qualifies for the exclusion, the assessor may, upon authorization by a county board of supervisors, require an eligible transferee to pay a one-time processing fee, collected at the time the claim is submitted, and reimbursed by the assessor if the claim is ineligible. The fee shall be subject to the provisions of Chapter 12.5 (commencing with Section 54985) of Part 1 of Division 2 of Title 5 of the Government Code and shall not exceed the amount of the actual and reasonable costs incurred by the assessor for reassessment work done due to failure to file the claim for exclusion or one hundred seventy-five dollars ($175), whichever is less.",
     "(3) The failure to file a certified claim for exclusion within the filing periods specified by this subdivision shall not be construed to limit any exclusion from being granted pursuant to a claim filed within the filing periods specified by subdivision (e)."]
  -- CA:69.5@RTC69.5.20113514
  | .originalSale =>
    ["(a) (1) Notwithstanding any other provision of law, pursuant to subdivision (a) of Section 2 of Article XIIIA of the California Constitution, any person over the age of 55 years, or any severely and permanently disabled person, who resides in property that is eligible for the homeowners’ exemption under subdivision (k) of Section 3 of Article XIII of the California Constitution and Section 218 may transfer, subject to the conditions and limitations provided in this section, the base year value of that property to any replacement dwelling of equal or lesser value that is located within the same county and is purchased or newly constructed by that person as his or her principal residence within two years of the sale by that person of the original property, provided that the base year value of the original property shall not be transferred to the replacement dwelling until the original property is sold.",
     "(2) Notwithstanding the limitation in paragraph (1) requiring that the original property and the replacement dwelling be located in the same county, this limitation shall not apply in any county in which the county board of supervisors, after consultation with local affected agencies within the boundaries of the county, adopts an ordinance making the provisions of paragraph (1) also applicable to situations in which replacement dwellings are located in that county and the original properties are located in another county within this state. The authorization contained in this paragraph shall be applicable in a county only if the ordinance adopted by the board of supervisors complies with all of the following requirements:",
     "(A) It is adopted only after consultation between the board of supervisors and all other local affected agencies within the county’s boundaries.",
     "(B) It requires that all claims for transfers of base year value from original property located in another county be granted if the claims meet the applicable requirements of both subdivision (a) of Section 2 of Article XIIIA of the California Constitution and this section.",
     "(C) It requires that all base year valuations of original property located in another county and determined by its assessor be accepted in connection with the granting of claims for transfers of base year value.",
     "(D) It provides that its provisions are operative for a period of not less than five years.",
     "(E) The ordinance specifies the date on and after which its provisions shall be applicable. However, the date specified shall not be earlier than November 9, 1988. The specified applicable date may be a date earlier than the date the county adopts the ordinance.",
     "(b) In addition to meeting the requirements of subdivision (a), any person claiming the property tax relief provided by this section shall be eligible for that relief only if the following conditions are met:",
     "(1) The claimant is an owner and a resident of the original property either at the time of its sale, or at the time when the original property was substantially damaged or destroyed by misfortune or calamity, or within two years of the purchase or new construction of the replacement dwelling.",
     "(2) The original property is eligible for the homeowners’ exemption, as the result of the claimant’s ownership and occupation of the property as his or her principal residence, either at the time of its sale, or at the time when the original property was substantially damaged or destroyed by misfortune or calamity, or within two years of the purchase or new construction of the replacement dwelling.",
     "(3) At the time of the sale of the original property, the claimant or the claimant’s spouse who resides with the claimant is at least 55 years of age, or is severely and permanently disabled.",
     "(4) At the time of claiming the property tax relief provided by subdivision (a), the claimant is an owner of a replacement dwelling and occupies it as his or her principal place of residence and, as a result thereof, the property is currently eligible for the homeowners’ exemption or would be eligible for the exemption except that the property is already receiving the exemption because of an exemption claim filed by the previous owner.",
     "(5) The original property of the claimant is sold by him or her within two years of the purchase or new construction of the replacement dwelling. For purposes of this paragraph, the purchase or new construction of the replacement dwelling includes the purchase of that portion of land on which the replacement building, structure, or other shelter constituting a place of abode of the claimant will be situated and that, pursuant to paragraph (3) of subdivision (g), constitutes a part of the replacement dwelling.",
     "(6) Except as otherwise provided in paragraph (2) of subdivision (a), the replacement dwelling, including that portion of land on which it is situated that is specified in paragraph (5), is located entirely within the same county as the claimant’s original property.",
     "(7) The claimant has not previously been granted, as a claimant, the property tax relief provided by this section, except that this paragraph shall not apply to any person who becomes severely and permanently disabled subsequent to being granted, as a claimant, the property tax relief provided by this section for any person over the age of 55 years. In order to prevent duplication of claims under this section within this state, county assessors shall report quarterly to the State Board of Equalization that information from claims filed in accordance with subdivision (f) and from county records as is specified by the board necessary to identify fully all claims under this section allowed by assessors and all claimants who have thereby received relief. The board may specify that the information include all or a part of the names and social security numbers of claimants and their spouses and the identity and location of the replacement dwelling to which the claim applies. The information may be required in the form of data processing media or other media and in a format that is compatible with the recordkeeping processes of the counties and the auditing procedures of the state.",
     "(c) The property tax relief provided by this section shall be available if the original property or the replacement dwelling, or both, of the claimant includes, but is not limited to, either of the following:",
     "(1) A unit or lot within a cooperative housing corporation, a community apartment project, a condominium project, or a planned unit development. If the unit or lot constitutes the original property of the claimant, the assessor shall transfer to the claimant’s replacement dwelling only the base year value of the claimant’s unit or lot and his or her share in any common area reserved as an appurtenance of that unit or lot. If the unit or lot constitutes the replacement dwelling of the claimant, the assessor shall transfer the base year value of the claimant’s original property only to the unit or lot of the claimant and any share of the claimant in any common area reserved as an appurtenance of that unit or lot.",
     "(2) A manufactured home or a manufactured home and any land owned by the claimant on which the manufactured home is situated. For purposes of this paragraph, “land owned by the claimant” includes a pro rata interest in a resident-owned mobilehome park that is assessed pursuant to subdivision (b) of Section 62.1.",
     "(A) If the manufactured home or the manufactured home and the land on which it is situated constitutes the claimant’s original property, the assessor shall transfer to the claimant’s replacement dwelling either the base year value of the manufactured home or the base year value of the manufactured home and the land on which it is situated, as appropriate. If the manufactured home dwelling that constitutes the original property of the claimant includes an interest in a resident-owned mobilehome park, the assessor shall transfer to the claimant’s replacement dwelling the base year value of the claimant’s manufactured home and his or her pro rata portion of the real property of the park. No transfer of base year value shall be made by the assessor of that portion of land that does not constitute a part of the original property, as provided in paragraph (4) of subdivision (g).",
     "(B) If the manufactured home or the manufactured home and the land on which it is situated constitutes the claimant’s replacement dwelling, the assessor shall transfer the base year value of the claimant’s original property either to the manufactured home or the manufactured home and the land on which it is situated, as appropriate. If the manufactured home dwelling that constitutes the replacement dwelling of the claimant includes an interest in a resident-owned mobilehome park, the assessor shall transfer the base year value of the claimant’s original property to the manufactured home of the claimant and his or her pro rata portion of the park. No transfer of base year value shall be made by the assessor to that portion of land that does not constitute a part of the replacement dwelling, as provided in paragraph (3) of subdivision (g).",
     "This subdivision shall be subject to the limitations specified in subdivision (d).",
     "(d) The property tax relief provided by this section shall be available to a claimant who is the coowner of the original property, as a joint tenant, a tenant in common, a community property owner, or a present beneficiary of a trust subject to the following limitations:",
     "(1) If a single replacement dwelling is purchased or newly constructed by all of the coowners and each coowner retains an interest in the replacement dwelling, the claimant shall be eligible under this section whether or not any or all of the remaining coowners would otherwise be eligible claimants.",
     "(2) If two or more replacement dwellings are separately purchased or newly constructed by two or more coowners and more than one coowner would otherwise be an eligible claimant, only one coowner shall be eligible under this section. These coowners shall determine by mutual agreement which one of them shall be deemed eligible.",
     "(3) If two or more replacement dwellings are separately purchased or newly constructed by two coowners who held the original property as community property, only the coowner who has attained the age of 55 years, or is severely and permanently disabled, shall be eligible under this section. If both spouses are over 55 years of age, they shall determine by mutual agreement which one of them is eligible.",
     "In the case of coowners whose original property is a multiunit dwelling, the limitations imposed by paragraphs (2) and (3) shall only apply to coowners who occupied the same dwelling unit within the original property at the time specified in paragraph (2) of subdivision (b).",
     "(e) Upon the sale of original property, the assessor shall determine a new base year value for that property in accordance with subdivision (a) of Section 2 of Article XIIIA of the California Constitution and Section 110.1, whether or not a replacement dwelling is subsequently purchased or newly constructed by the former owner or owners of the original property.",
     "This section shall not apply unless the transfer of the original property is a change in ownership that either (1) subjects that property to reappraisal at its current fair market value in accordance with Section 110.1 or 5803 or (2) results in a base year value determined in accordance with this section, Section 69, or Section 69.3 because the property qualifies under this section, Section 69, or Section 69.3 as a replacement dwelling or property.",
     "(f) (1) A claimant shall not be eligible for the property tax relief provided by this section unless the claimant provides to the assessor, on a form that shall be designed by the State Board of Equalization and that the assessor shall make available upon request, the following information:",
     "(A) The name and social security number of each claimant and of any spouse of the claimant who is a record owner of the replacement dwelling.",
     "(B) Proof that the claimant or the claimant’s spouse who resided on the original property with the claimant was, at the time of its sale, at least 55 years of age, or severely and permanently disabled. Proof of severe and permanent disability shall be considered a certification, signed by a licensed physician and surgeon of appropriate specialty, attesting to the claimant’s severely and permanently disabled condition. In the absence of available proof that a person is over 55 years of age, the claimant shall certify under penalty of perjury that the age requirement is met. In the case of a severely and permanently disabled claimant either of the following shall be submitted:",
     "(i) A certification, signed by a licensed physician or surgeon of appropriate specialty that identifies specific reasons why the disability necessitates a move to the replacement dwelling and the disability-related requirements, including any locational requirements, of a replacement dwelling. The claimant shall substantiate that the replacement dwelling meets disability-related requirements so identified and that the primary reason for the move to the replacement dwelling is to satisfy those requirements. If the claimant, or the claimant’s spouse or guardian, so declares under penalty of perjury, it shall be rebuttably presumed that the primary purpose of the move to the replacement dwelling is to satisfy identified disability-related requirements.",
     "(ii) The claimant’s substantiation that the primary purpose of the move to the replacement dwelling is to alleviate financial burdens caused by the disability. If the claimant, or the claimant’s spouse or guardian, so declares under penalty of perjury, it shall be rebuttably presumed that the primary purpose of the move is to alleviate the financial burdens caused by the disability.",
     "(C) The address and, if known, the assessor’s parcel number of the original property.",
     "(D) The date of the claimant’s sale of the original property and the date of the claimant’s purchase or new construction of a replacement dwelling.",
     "(E) A statement by the claimant that he or she occupied the replacement dwelling as his or her principal place of residence on the date of the filing of his or her claim.",
     "(F) Any claim under this section shall be filed within three years of the date the replacement dwelling was purchased or the new construction of the replacement dwelling was completed subject to subdivision (k) or (m).",
     "(2) A claim for transfer of base year value under this section that is filed after the expiration of the filing period set forth in subparagraph (F) of paragraph (1) shall be considered by the assessor, subject to all of the following conditions:",
     "(A) Any base year value transfer granted pursuant to that claim shall apply commencing with the lien date of the assessment year in which the claim is filed.",
     "(B) The full cash value of the replacement property in the assessment year described in subparagraph (A) shall be the base year value of the real property in the assessment year in which the base year value was transferred, factored to the assessment year described in subparagraph (A) for both of the following:",
     "(i) Inflation as annually determined in accordance with paragraph (1) of subdivision (a) of Section 51.",
     "(ii) Any subsequent new construction occurring with respect to the subject real property that does not qualify for property tax relief pursuant to the criteria set forth in subparagraphs (A) and (B) of paragraph (4) of subdivision (h).",
     "(g) For purposes of this section:",
     "(1) “Person over the age of 55 years” means any person or the spouse of any person who has attained the age of 55 years or older at the time of the sale of the original property.",
     "(2) “Base year value of the original property” means its base year value, as determined in accordance with Section 110.1, with the adjustments permitted by subdivision (b) of Section 2 of Article XIIIA of the California Constitution and subdivision (f) of Section 110.1, determined as of the date immediately prior to the date that the original property is sold by the claimant, or in the case where the original property has been substantially damaged or destroyed by misfortune or calamity and the owner does not rebuild on the original property, determined as of the date immediately prior to the misfortune or calamity.",
     "If the replacement dwelling is purchased or newly constructed after the transfer of the original property, “base year value of the original property” also includes any inflation factor adjustments permitted by subdivision (f) of Section 110.1 for the period subsequent to the sale of the original property. The base year or years used to compute the “base year value of the original property” shall be deemed to be the base year or years of any property to which that base year value is transferred pursuant to this section.",
     "(3) “Replacement dwelling” means a building, structure, or other shelter constituting a place of abode, whether real property or personal property, that is owned and occupied by a claimant as his or her principal place of residence, and any land owned by the claimant on which the building, structure, or other shelter is situated. For purposes of this paragraph, land constituting a part of a replacement dwelling includes only that area of reasonable size that is used as a site for a residence, and “land owned by the claimant” includes land for which the claimant either holds a leasehold interest described in subdivision (c) of Section 61 or a land purchase contract. Each unit of a multiunit dwelling shall be considered a separate replacement dwelling. For purposes of this paragraph, “area of reasonable size that is used as a site for a residence” includes all land if any nonresidential uses of the property are only incidental to the use of the property as a residential site. For purposes of this paragraph, “land owned by the claimant” includes an ownership interest in a resident-owned mobilehome park that is assessed pursuant to subdivision (b) of Section 62.1.",
     "(4) “Original property” means a building, structure, or other shelter constituting a place of abode, whether real property or personal property, that is owned and occupied by a claimant as his or her principal place of residence, and any land owned by the claimant on which the building, structure, or other shelter is situated. For purposes of this paragraph, land constituting a part of the original property includes only that area of reasonable size that is used as a site for a residence, and “land owned by the claimant” includes land for which the claimant either holds a leasehold interest described in subdivision (c) of Section 61 or a land purchase contract. Each unit of a multiunit dwelling shall be considered a separate original property. For purposes of this paragraph, “area of reasonable size that is used as a site for a residence” includes all land if any nonresidential uses of the property are only incidental to the use of the property as a residential site. For purposes of this paragraph, “land owned by the claimant” includes an ownership interest in a resident-owned mobilehome park that is assessed pursuant to subdivision (b) of Section 62.1.",
     "(5) “Equal or lesser value” means that the amount of the full cash value of a replacement dwelling does not exceed one of the following:",
     "(A) One hundred percent of the amount of the full cash value of the original property if the replacement dwelling is purchased or newly constructed prior to the date of the sale of the original property.",
     "(B) One hundred and five percent of the amount of the full cash value of the original property if the replacement dwelling is purchased or newly constructed within the first year following the date of the sale of the original property.",
     "(C) One hundred and ten percent of the amount of the full cash value of the original property if the replacement dwelling is purchased or newly constructed within the second year following the date of the sale of the original property.",
     "For the purposes of this paragraph, except as otherwise provided in paragraph (4) of subdivision (h), if the replacement dwelling is, in part, purchased and, in part, newly constructed, the date the “replacement dwelling is purchased or newly constructed” is the date of purchase or the date of completion of construction, whichever is later.",
     "(6) “Full cash value of the replacement dwelling” means its full cash value, determined in accordance with Section 110.1, as of the date on which it was purchased or new construction was completed, and after the purchase or the completion of new construction.",
     "(7) “Full cash value of the original property” means, either:",
     "(A) Its new base year value, determined in accordance with subdivision (e), without the application of subdivision (h) of Section 2 of Article XIIIA of the California Constitution, plus the adjustments permitted by subdivision (b) of Section 2 of Article XIIIA and subdivision (f) of Section 110.1 for the period from the date of its sale by the claimant to the date on which the replacement property was purchased or new construction was completed.",
     "(B) In the case where the original property has been substantially damaged or destroyed by misfortune or calamity and the owner does not rebuild on the original property, its full cash value, as determined in accordance with Section 110, immediately prior to its substantial damage or destruction by misfortune or calamity, as determined by the county assessor of the county in which the property is located, without the application of subdivision (h) of Section 2 of Article XIIIA of the California Constitution, plus the adjustments permitted by subdivision (b) of Section 2 of Article XIIIA of the California Constitution and subdivision (f) of Section 110.1, for the period from the date of its sale by the claimant to the date on which the replacement property was purchased or new construction was completed.",
     "(8) “Sale” means any change in ownership of the original property for consideration.",
     "(9) “Claimant” means any person claiming the property tax relief provided by this section. If a spouse of that person is a record owner of the replacement dwelling, the spouse is also a claimant for purposes of determining whether in any future claim filed by the spouse under this section the condition of eligibility specified in paragraph (7) of subdivision (b) has been met.",
     "(10) “Property that is eligible for the homeowners’ exemption” includes property that is the principal place of residence of its owner and is entitled to exemption pursuant to Section 205.5.",
     "(11) “Person” means any individual, but does not include any firm, partnership, association, corporation, company, or other legal entity or organization of any kind. “Person” includes an individual who is the present beneficiary of a trust.",
     "(12) “Severely and permanently disabled” means any person described in subdivision (b) of Section 74.3.",
     "(13) For the purposes of this section, property is “substantially damaged or destroyed by misfortune or calamity” if either the land or the improvements sustain physical damage amounting to more than 50 percent of either the land’s or the improvement’s full cash value immediately prior to the misfortune or calamity. Damage includes a diminution in the value of property as a result of restricted access to the property where the restricted access was caused by the misfortune or calamity and is permanent in nature.",
     "(h) (1) Upon the timely filing of a claim described in subparagraph (F) of paragraph (1) of subdivision (f), the assessor shall adjust the new base year value of the replacement dwelling in conformity with this section. This adjustment shall be made as of the latest of the following dates:",
     "(A) The date the original property is sold.",
     "(B) The date the replacement dwelling is purchased.",
     "(C) The date the new construction of the replacement dwelling is completed.",
     "(2) Any taxes that were levied on the replacement dwelling prior to the filing of the claim on the basis of the replacement dwelling’s new base year value, and any allowable annual adjustments thereto, shall be canceled or refunded to the claimant to the extent that the taxes exceed the amount that would be due when determined on the basis of the adjusted new base year value.",
     "(3) Notwithstanding Section 75.10, Chapter 3.5 (commencing with Section 75) shall be utilized for purposes of implementing this subdivision, including adjustments of the new base year value of replacement dwellings acquired prior to the sale of the original property.",
     "(4) In the case where a claim under this section has been timely filed and granted, and new construction is performed upon the replacement dwelling subsequent to the transfer of base year value, the property tax relief provided by this section also shall apply to the replacement dwelling, as improved, and thus there shall be no reassessment upon completion of the new construction if both of the following conditions are met:",
     "(A) The new construction is completed within two years of the date of the sale of the original property and the owner notifies the assessor in writing of completion of the new construction within six months after completion.",
     "(B) The fair market value of the new construction on the date of completion, plus the full cash value of the replacement dwelling on the date of acquisition, is not more than the full cash value of the original property as determined pursuant to paragraph (7) of subdivision (g) for purposes of granting the original claim.",
     "(i) Any claimant may rescind a claim for the property tax relief provided by this section and shall not be considered to have received that relief for purposes of paragraph (7) of subdivision (b), and the assessor shall grant the rescission, if a written notice of rescission is delivered to the office of the assessor as follows:",
     "(1) A written notice of rescission signed by the original filing claimant or claimants is delivered to the office of the assessor in which the original claim was filed.",
     "(2) (A) Except as otherwise provided in this paragraph, the notice of rescission is delivered to the office of the assessor before the date that the county first issues, as a result of relief granted under this section, a refund check for property taxes imposed upon the replacement dwelling. If granting relief will not result in a refund of property taxes, then the notice shall be delivered before payment is first made of any property taxes, or any portion thereof, imposed upon the replacement dwelling consistent with relief granted under this section. If payment of the taxes is not made, then notice shall be delivered before the first date that those property taxes, or any portion thereof, imposed upon the replacement dwelling, consistent with relief granted under this section, are delinquent.",
     "(B) Notwithstanding any other provision in this division, any time the notice of rescission is delivered to the office of the assessor within six years after relief was granted, provided that the replacement property has been vacated as the claimant’s principal place of residence within 90 days after the original claim was filed, regardless of whether the property continues to receive the homeowners’ exemption. If the rescission increases the base year value of a property, or the homeowners’ exemption has been incorrectly allowed, appropriate escape assessments or supplemental assessments, including interest as provided in Section 506, shall be imposed. The limitations periods for any escape assessments or supplemental assessments shall not commence until July 1 of the assessment year in which the notice of rescission is delivered to the office of the assessor.",
     "(3) The notice is accompanied by the payment of a fee as the assessor may require, provided that the fee shall not exceed an amount reasonably related to the estimated cost of processing a rescission claim, including both direct costs and developmental and indirect costs, such as costs for overhead, personnel, supplies, materials, office space, and computers.",
     "(j) (1) With respect to the transfer of base year value of original properties to replacement dwellings located in the same county, this section, except as provided in paragraph (3) or (4), shall apply to any replacement dwelling that is purchased or newly constructed on or after November 6, 1986.",
     "(2) With respect to the transfer of base year value of original properties to replacement dwellings located in different counties, except as provided in paragraph (4), this section shall apply to any replacement dwelling that is purchased or newly constructed on or after the date specified in accordance with subparagraph (E) of paragraph (2) of subdivision (a) in the ordinance of the county in which the replacement dwelling is located, but shall not apply to any replacement dwelling which was purchased or newly constructed before November 9, 1988.",
     "(3) With respect to the transfer of base year value by a severely and permanently disabled person, this section shall apply only to replacement dwellings that are purchased or newly constructed on or after June 6, 1990.",
     "(4) The amendments made to subdivision (e) by the act adding this paragraph shall apply only to replacement dwellings under Section 69 that are acquired or newly constructed on or after October 20, 1991, and shall apply commencing with the 1991–92 fiscal year.",
     "(k) (1) In the case in which a county adopts an ordinance pursuant to paragraph (2) of subdivision (a) that establishes an applicable date which is more than three years prior to the date of adoption of the ordinance, those potential claimants who purchased or constructed replacement dwellings more than three years prior to the date of adoption of the ordinance and who would, therefore, be precluded from filing a timely claim, shall be deemed to have timely filed a claim if the claim is filed within three years after the date that the ordinance is adopted. This paragraph may not be construed as a waiver of any other requirement of this section.",
     "(2) In the case in which a county assessor corrects a base year value to reflect a pro rata change in ownership of a resident-owned mobilehome park that occurred between January 1, 1989, and January 1, 2002, pursuant to paragraph (4) of subdivision (b) of Section 62.1, those claimants who purchased or constructed replacement dwellings more than three years prior to the correction and who would, therefore, be precluded from filing a timely claim, shall be deemed to have timely filed a claim if the claim is filed within three years of the date of notice of the correction of the base year value to reflect the pro rata change in ownership. This paragraph may not be construed as a waiver of any other requirement of this section.",
     "(3) This subdivision does not apply to a claimant who has transferred his or her replacement dwelling prior to filing a claim.",
     "(4) The property tax relief provided by this section, but filed under this subdivision, shall apply prospectively only, commencing with the lien date of the assessment year in which the claim is filed. There shall be no refund or cancellation of taxes prior to the date that the claim is filed.",
     "(l) No escape assessment may be levied if a transfer of base year value under this section has been erroneously granted by the assessor pursuant to an expired ordinance authorizing intercounty transfers of base year value.",
     "(m) (1) The amendments made to subdivisions (b) and (g) of this section by Chapter 613 of the Statutes of 2001 shall apply:",
     "(A) With respect to the transfer of base year value of original properties to replacement dwellings located in the same county, to any replacement dwelling that is purchased or newly constructed on or after November 6, 1986.",
     "(B) With respect to the transfer of base year value of original properties to replacement dwellings located in different counties, to any replacement dwelling that is purchased or newly constructed on or after the date specified in accordance with subparagraph (E) of paragraph (2) of subdivision (a) in the ordinance of the county in which the replacement dwelling is located, but not to any replacement dwelling that was purchased or newly constructed before November 9, 1988.",
     "(C) With respect to the transfer of base year value by a severely and permanently disabled person, to replacement dwellings that are purchased or newly constructed on or after June 6, 1990.",
     "(2) The property tax relief provided by this section in accordance with this subdivision shall apply prospectively only commencing with the lien date of the assessment year in which the claim is filed. There shall be no refund or cancellation of taxes prior to the date that the claim is filed.",
     "(n) A claim filed under this section is not a public document and is not subject to public inspection, except that a claim shall be available for inspection by the claimant or the claimant’s spouse, the claimant’s or the claimant’s spouse’s legal representative, the trustee of a trust in which the claimant or the claimant’s spouse is a present beneficiary, and the executor or administrator of the claimant’s or the claimant’s spouse’s estate.",
     "(o) The amendments made to this section by the act adding this subdivision shall apply commencing with the lien date for the 2012–13 fiscal year."]
  -- CA:68@RTC68.20154543
  | .condemnation =>
    ["(a) For purposes of Section 2 of Article XIIIA of the Constitution, the term “change in ownership” shall not include the acquisition of real property as a replacement for comparable property if the person acquiring the real property has been displaced from property in this state by eminent domain proceedings, by acquisition by a public entity, or by governmental action which has resulted in a judgment of inverse condemnation.",
     "The adjusted base year value of the property acquired shall be the lower of the fair market value of the property acquired or the value which is the sum of the following:",
     "(1) The adjusted base year value of the property from which the person was displaced.",
     "(2) The amount, if any, by which the full cash value of the property acquired exceeds 120 percent of the amount received by the person for the property from which the person was displaced.",
     "The provisions of this section shall apply to eminent domain proceedings, acquisitions, or judgments of inverse condemnation after March 1, 1975, and shall affect only those assessments of that property which occur after June 8, 1982.",
     "(b) (1) A person acquiring replacement property shall request assessment under this section. A request made after four years following the date the property was acquired by eminent domain or purchase, or the date the judgment of inverse condemnation becomes final, shall be subject to subdivision (c).",
     "(2) A change in the adjusted base year value of the replacement property acquired, resulting from the application of the provisions of this section, shall be deemed to be effective on the first day of the month following the month in which the property is acquired. The change in value shall be treated as a change in ownership for the purpose of placing supplemental assessments on the supplemental roll pursuant to Chapter 3.5 (commencing with Section 75). The assessor shall, however, appraise the replacement property acquired in accordance with the provisions of this section rather than the provisions of Section 75.10. The provisions of Chapter 3.5 shall be liberally construed in order to provide the benefits of this section and Section 2 of Article XIII A of the California Constitution to affected property owners at the earliest possible date.",
     "(c) A request for assessment under this section that is made after four years following the date the property was acquired by eminent domain or purchase, or the date the judgment of inverse condemnation becomes final, shall apply to the lien dates for the last four fiscal years with appropriate roll corrections, refunds, or cancellations. Under an assessment granted pursuant to that request, the assessor shall adjust the base year value of the replacement property acquired in accordance with this section and make adjustments for both of the following:",
     "(1) Inflation, as annually determined in accordance with paragraph (1) of subdivision (a) of Section 51.",
     "(2) Any subsequent new construction occurring with respect to the subject real property."]
  -- CA:70@RTC70.20083361
  | .definitionOfWork =>
    ["(a) “Newly constructed” and “new construction” means:",
     "(1) Any addition to real property, whether land or improvements, including fixtures, since the last lien date; and",
     "(2) Any alteration of land or of any improvement, including fixtures, since the last lien date that constitutes a major rehabilitation thereof or that converts the property to a different use.",
     "(b) Any rehabilitation, renovation, or modernization that converts an improvement or fixture to the substantial equivalent of a new improvement or fixture is a major rehabilitation of that improvement or fixture.",
     "(c) Notwithstanding subdivisions (a) and (b), where real property has been damaged or destroyed by misfortune or calamity, “newly constructed” and “new construction” does not mean any timely reconstruction of the real property, or portion thereof, where the property after reconstruction is substantially equivalent to the property prior to damage or destruction. Any reconstruction of real property, or portion thereof, that is not substantially equivalent to the damaged or destroyed property, shall be deemed to be new construction and only that portion that exceeds substantially equivalent reconstruction shall have a new base year value determined pursuant to Section 110.1.",
     "(d) (1) Notwithstanding subdivisions (a) and (b), where a tank must be improved, upgraded, or replaced to comply with federal, state, and local regulations on underground storage tanks, “newly constructed” and “new construction” does not mean the improvement, upgrade, or replacement of a tank to meet compliance standards, and the improvement, upgrade, or replacement shall be considered to have been performed for the purpose of normal maintenance and repair.",
     "(2) Notwithstanding subdivisions (a) and (b), where a structure, or any portion thereof, was reconstructed, as a consequence of completing work on an underground storage tank to comply with federal, state, and local regulations on these tanks, timely reconstruction of the structure shall be considered to have been performed for the purpose of normal maintenance and repair where the structure, or portion thereof, after reconstruction is substantially equivalent to the prior structure in size, utility, and function."]
  -- CA:70.5@RTC70.5.20255491
  | .catastrophe =>
    ["(a) Notwithstanding Section 70, and pursuant to Section 2 of Article XIIIA of the California Constitution, the base year value of property that is substantially damaged or destroyed by a disaster, as declared by the Governor, may be applied to replacement property reconstructed on the site of the damaged or destroyed property within five years after the disaster as a replacement for the substantially damaged or destroyed property if that reconstructed property is comparable to the substantially damaged or destroyed property. A person who owns substantially damaged or destroyed property that receives property tax relief under this section shall not be eligible for property tax relief provided under Section 69.",
     "(b) (1) The replacement base year value of the reconstructed property shall be determined in accordance with this section.",
     "(2) The assessor shall use the following procedure in determining the appropriate base year value of the reconstructed property:",
     "(A) If the full cash value of the reconstructed property does not exceed 120 percent of the full cash value of the property substantially damaged or destroyed, then the adjusted base year value of the property substantially damaged or destroyed shall apply to the reconstructed property as its base year value.",
     "(B) If the full cash value of the reconstructed property exceeds 120 percent of the full cash value of the property substantially damaged or destroyed, then the amount of the full cash value over 120 percent of the full cash value of the property substantially damaged or destroyed shall be added to the adjusted base year value of the original property substantially damaged or destroyed. The sum of these amounts shall become the reconstructed property’s base year value.",
     "(C) If the full cash value of the reconstructed property is less than the adjusted base year value of the original property substantially damaged or destroyed, then that lower value shall become the reconstructed property’s base year value.",
     "(D) The full cash value of the property substantially damaged or destroyed shall be the amount of its full cash value immediately prior to its substantial damage or destruction, as determined by the county assessor of the county in which the property is located.",
     "(c) For purposes of this section:",
     "(1) Property is substantially damaged or destroyed if the improvements sustain physical damage amounting to more than 50 percent of the improvements’ full cash value immediately prior to the disaster.",
     "(2) Reconstructed property shall be considered comparable to the original property substantially damaged or destroyed if it is similar in size, utility, and function to the property which it replaces. For purposes of this paragraph:",
     "(A) Property is similar in function if the reconstructed property is subject to similar governmental restrictions, such as zoning.",
     "(B) (i) Both the size and utility of property are interrelated and associated with value. Property shall be considered similar in size and utility only to the extent that the reconstructed property is, or is intended to be, used in the same manner as the original property substantially damaged or destroyed and its full cash value does not exceed 120 percent of the full cash value of the original property substantially damaged or destroyed.",
     "(ii) A reconstructed property or any portion of reconstructed property used or intended to be used for a purpose substantially different than the use made of the original property substantially damaged or destroyed shall to the extent of the dissimilar use be considered not similar in utility.",
     "(iii) A reconstructed property or any portion of reconstructed property that satisfies the use requirement but has a full cash value that exceeds 120 percent of the full cash value of the original property substantially damaged or destroyed shall be considered, to the extent of the excess, not similar in utility and size.",
     "(C) To the extent that reconstructed property or any portion of reconstructed property is not similar in function, size, and utility, the property or portion of that property shall be considered to be newly constructed.",
     "(3) “Disaster” means a major misfortune or calamity in an area subsequently proclaimed by the Governor to be in a state of disaster as a result of that misfortune or calamity.",
     "(d) Only the owner or owners of the property substantially damaged or destroyed, whether one or more individuals, partnerships, corporations, other legal entities, or a combination thereof, shall be eligible to receive property tax relief under this section. Relief under this section shall be granted to an owner or owners of substantially damaged or destroyed property who have reconstructed that property.",
     "(e) (1) Notwithstanding any law, the time period specified in subdivision (a) to apply the base year value of qualified property to replacement property reconstructed on the site of the damaged or destroyed property is extended by three years if the qualified property was substantially damaged or destroyed on or after November 1, 2018, but on or before November 30, 2018.",
     "(2) This subdivision shall apply to the determination of base year values for the 2018–19 fiscal year and fiscal years thereafter.",
     "(3) For purposes of this subdivision, “qualified property” means property that was substantially damaged or destroyed, as described in paragraph (1) of subdivision (c), by the 2018 Woolsey Fire disaster or by the 2018 Camp Fire disaster, as proclaimed by the Governor.",
     "(f) (1) Notwithstanding any law, the time period specified in subdivision (a) to apply the base year value of qualified property to replacement property reconstructed on the site of the damaged or destroyed property is extended by three years if the qualified property was substantially damaged or destroyed on or after November 1, 2024, but before February 1, 2025.",
     "(2) This subdivision shall apply to the determination of base year values for the 2025–26 fiscal year and fiscal years thereafter.",
     "(3) For purposes of this subdivision, “qualified property” means property that was substantially damaged or destroyed, as described in paragraph (1) of subdivision (c), by the 2025 Palisades Fire, Eaton Fire, Hurst Fire, Lidia Fire, Sunset Fire, or Woodley Fire, or the 2024 Mountain Fire or Franklin Fire, for which the Governor proclaimed a state of emergency.",
     "(g) This section shall apply to real property damaged or destroyed by misfortune or calamity on or after January 1, 2017."]
  -- CA:72@RTC72.201932918
  | .plans =>
    ["(a) A copy of any building permit issued by any city, county, city and county, or any entity authorized to issue a building permit shall be transmitted by each issuing entity to the county assessor as soon as possible after the date of issuance.",
     "(b) A copy of any certificate of occupancy or other document that shows the date of completion of new construction issued or finalized by any city, county, city and county, or any entity authorized to issue a building permit, shall be transmitted by each entity to the county assessor within 30 days after the date of issuance or finalization.",
     "(c) At the time an assessee files, or causes to be filed, an approved set of building plans with the issuing entity a scale copy of the floor plans and exterior dimensions of the building designated for the county assessor shall be filed by the assessee or the assessee’s designee. The scale copy shall be in sufficient detail to allow the assessor to determine the square footage of the building and, in the case of a residential building, the intended use of each room. The county assessor may require the floor plans be provided to the county assessor in an electronic format, if available. An assessee, or the assessee’s designee, where multiple units are to be constructed from the same set of building plans, may file only one scale copy of floor plans and exterior dimensions, so long as each application for a building permit with respect to those building plans specifically identifies the scale copy filed pursuant to this section. However, where the square footage of any one of the multiple units is altered, an assessee, or the assessee’s designee, shall file a scale copy of the floor plan and exterior dimensions that specifically identifies the alteration from the previously filed scale copy. The receiving authority shall transmit that copy to the county assessor as soon as possible after the final plans are approved.",
     "(d) The board of supervisors of a county may enact, by a majority vote of its entire membership, an ordinance, resolution, or board order that requires the local agency that approves the tentative map or maps, and any conditions of approval for the tentative map or maps that are filed with a county or a city in that county, to submit a copy of the map or maps, and any conditions of approval for the tentative map or maps, to the county assessor as soon as possible after the map or maps are filed. The ordinance, resolution, or board order may require that the map or maps be provided to the county assessor in an electronic format, if available in that form."]
  -- CA:73@RTC73.20253281.5
  | .installedSolar =>
    ["(a) Pursuant to the authority granted to the Legislature pursuant to paragraph (1) of subdivision (c) of Section 2 of Article XIIIA of the California Constitution, the term “newly constructed,” as used in subdivision (a) of Section 2 of Article XIIIA of the California Constitution, does not include the construction or addition of any active solar energy system, as defined in subdivision (b).",
     "(b) (1) “Active solar energy system” means a system that, upon completion of the construction of a system as part of a new property or the addition of a system to an existing property, uses solar devices, which are thermally isolated from living space or any other area where the energy is used, to provide for the collection, storage, or distribution of solar energy.",
     "(2) “Active solar energy system” does not include solar swimming pool heaters or hot tub heaters.",
     "(3) Active solar energy systems may be used for any of the following:",
     "(A) Domestic, recreational, therapeutic, or service water heating.",
     "(B) Space conditioning.",
     "(C) Production of electricity.",
     "(D) Process heat.",
     "(E) Solar mechanical energy.",
     "(c) For the purposes of this section, “occupy or use” has the same meaning as defined in Section 75.12.",
     "(d) (1) (A) The Legislature finds and declares that the definition of spare parts in this paragraph is declarative of the intent of the Legislature, in prior statutory enactments of this section that excluded active solar energy systems from the term “newly constructed,” as used in the California Constitution, thereby creating a tax appraisal exclusion.",
     "(B) An active solar energy system that uses solar energy in the production of electricity includes storage devices, power conditioning equipment, transfer equipment, and parts related to the functioning of those items. In general, the use of solar energy in the production of electricity involves the transformation of sunlight into electricity through the use of devices such as solar cells or other solar collecting equipment. However, an active solar energy system used in the production of electricity includes only equipment used up to, but not including, the stage of conveyance or use of the electricity. For the purpose of this paragraph, the term “parts” includes spare parts that are owned by the owner of, or the maintenance contractor for, an active solar energy system that uses solar energy in the production of electricity and which spare parts were specifically purchased, designed, or fabricated by or for that owner or maintenance contractor for installation in an active solar energy system that uses solar energy in the production of electricity, thereby including those parts in the tax appraisal exclusion created by this section.",
     "(2) An active solar energy system that uses solar energy in the production of electricity also includes pipes and ducts that are used exclusively to carry energy derived from solar energy. Pipes and ducts that are used to carry both energy derived from solar energy and from energy derived from other sources are active solar energy system property only to the extent of 75 percent of their full cash value.",
     "(3) An active solar energy system that uses solar energy in the production of electricity does not include auxiliary equipment, such as furnaces and hot water heaters, that use a source of power other than solar energy to provide usable energy. An active solar energy system that uses solar energy in the production of electricity does include equipment, such as ducts and hot water tanks, that is utilized by both auxiliary equipment and solar energy equipment, that is, dual use equipment. That equipment is active solar energy system property only to the extent of 75 percent of its full cash value.",
     "(e) (1) Notwithstanding any other law, for purposes of this section, “the construction or addition of any active solar energy system” includes the construction of an active solar energy system incorporated by the owner-builder in the initial construction of a new building that the owner-builder does not intend to occupy or use. The exclusion from “newly constructed” provided by this subdivision applies to the initial purchaser who purchased the new building from the owner-builder, but only if the owner-builder did not receive an exclusion under this section for the same active solar energy system and only if the initial purchaser purchased the new building prior to that building becoming subject to reassessment to the owner-builder, as described in subdivision (d) of Section 75.12. The assessor shall administer this subdivision in the following manner:",
     "(A) The initial purchaser of the building shall file a claim with the assessor and provide to the assessor any documents necessary to identify the value attributable to the active solar energy system included in the purchase price of the new building. The claim shall also identify the amount of any rebate for the active solar energy system provided to either the owner-builder or the initial purchaser by the Public Utilities Commission, the State Energy Resources Conservation and Development Commission, an electrical corporation, a local publicly owned electric utility, or any other agency of the State of California.",
     "(i) (I) The claim for an exclusion under this subdivision shall be considered timely if it is filed within three years of the date of purchase.",
     "(II) An otherwise valid claim for exclusion under this subdivision filed after the deadline set by subclause (I) shall be applied beginning on the lien date of the assessment year in which the claim is filed.",
     "(ii) The provisions of clause (i) shall become operative on January 1, 2027.",
     "(B) The assessor shall evaluate the claim and determine the portion of the purchase price that is attributable to the active solar energy system. The assessor shall then reduce the new base year value established as a result of the change in ownership of the new building by an amount equal to the difference between the following two amounts:",
     "(i) That portion of the value of the new building attributable to the active solar energy system.",
     "(ii) The total amount of all rebates, if any, described in subparagraph (A) that were provided to either the owner-builder or the initial purchaser.",
     "(C) The extension of the new construction exclusion to the initial purchaser of a newly constructed new building shall remain in effect only until there is a subsequent change in ownership of the new building.",
     "(2) The State Board of Equalization, in consultation with the California Assessors’ Association, shall prescribe the manner, documentation, and form for claiming the new construction exclusion required by this subdivision.",
     "(f) Notwithstanding any other law, the exclusion from new construction provided by this section shall remain in effect only until there is a subsequent change in ownership.",
     "(g) This section applies to property tax lien dates for the 1999–2000 fiscal year to the 2025–26 fiscal year, inclusive.",
     "(h) The amendments made to this section by the act that added this subdivision apply beginning with the lien date for the 2008–09 fiscal year.",
     "(i) (1) Except as provided in paragraph (2), this section shall remain in effect only until January 1, 2027.",
     "(2) Notwithstanding paragraph (1), active energy solar systems that qualify for an exclusion under this section prior to January 1, 2027, shall continue to be excluded on and after January 1, 2027, until there is a subsequent change in ownership.",
     "(j) Section 41 shall not apply to the extension of the exclusion under this section made by the act adding this subdivision."]
  -- CA:74@RTC74.19992001
  | .fireProtection =>
    ["(a) For purposes of subdivision (a) of Section 2 of Article XIII A of the Constitution, “newly constructed” does not include the construction or installation of any fire sprinkler system, other fire extinguishing system, fire detection system, or fire-related egress improvement that is constructed or installed on or after November 7, 1984.",
     "(b) Notwithstanding any other provision of this chapter or Chapter 3.5 (commencing with Section 75), neither “newly constructed” nor “new construction” includes the construction or installation of any fire sprinkler system, other fire extinguishing system, fire detection system, or fire-related egress improvement that is constructed or installed on or after November 7, 1984.",
     "(c) For purposes of this section:",
     "(1) “Fire sprinkler system” means any system intended to discharge water for the purpose of suppressing or extinguishing a fire, and includes a fire sprinkler system that derives its water from the domestic water supply of the building or structure of which it is a part.",
     "(2) “Other fire extinguishing system” means any system intended to suppress or to extinguish a fire other than by discharging water upon the fire. An “other fire extinguishing system” includes, but is not limited to, a component or application that, solely or primarily for the purposes of fire suppression or extinguishment, is made part of the heating, ventilating, or air-conditioning system of a building or structure, a wet chemical system, or a dry chemical system.",
     "(3) “Fire detection system” means any system or appliance intended to detect combustion, or the products thereof, and to activate an alarm or signal, whether audio, visual, or otherwise, including all equipment used to transmit fire alarm activations and related signals to a remote location. A fire detection system includes any system that serves additional functions, but this section shall only apply with respect to that portion of a system that is for fire detection purposes. No portion of a fire detection system as described in this paragraph shall be deemed to be personal property, or shall be deemed to be excluded from that fire detection system, by reason of being owned or controlled by a person other than the owner of property upon which the fire detection system was constructed or installed.",
     "(4) “Fire-related egress improvement” means any improvement intended to do either of the following:",
     "(A) Provide any new, or improve any existing, means of egress for individuals from a structure, or any portion thereof, in which a fire is in progress, as to which there is an imminent threat that a fire may soon be in progress, or as to which individuals therein might be subjected to health hazards or the risk of physical injury due to a fire elsewhere.",
     "(B) With respect to individuals who for any reason cannot evacuate a structure in which a fire is in progress, provide a means of safeguarding, or increasing the safety of, those individuals until the time that the rescue of those individuals can be effected.",
     "(5) “Existing building” means any building or structure already erected at the time that a fire sprinkler system, other fire extinguishing system, fire detection system, or fire-related egress improvement is constructed or installed in that building or structure.",
     "(d) Any system or improvement referred to in this section shall be deemed to have been constructed or installed on or after November 7, 1984, if the actual construction or installation thereof is completed on or after November 7, 1984, regardless of when the actual construction or installation thereof was commenced or any building permit pertaining thereto was issued.",
     "(e) This section applies only to fire sprinkler systems, other fire extinguishing systems, fire detection systems, and fire-related egress improvements, as defined in this section, that are constructed or installed in an existing building."]
  -- CA:74.3@RTC74.3.1994146191
  | .dwellingAccess =>
    ["(a) For purposes of subdivision (a) of Section 2 of Article XIIIA of the California Constitution, “newly constructed” does not include the construction, installation, or modification of any portion or structural component of an existing single- or multiple-family dwelling that is eligible for the homeowner’s exemption as described in Section 218, if the construction, installation, or modification is for the purpose of making the dwelling more accessible to a severely and permanently disabled person who is a permanent resident of the dwelling.",
     "(b) For purposes of this section, “a severely and permanently disabled person” is any person who has a physical disability or impairment, whether from birth or by reason of accident or disease, that results in a functional limitation as to employment or substantially limits one or more major life activities of that person, and that has been diagnosed as permanently affecting the person’s ability to function, including, but not limited to, any disability or impairment that affects sight, speech, hearing, or the use of any limbs.",
     "(c) For purposes of this section, “accessible” means that combination of elements with regard to any dwelling that provides for access to, circulation throughout, and the full use of, the dwelling and any fixture, facility, or item therein. The construction of an entirely new addition, such as a bedroom or bath, that duplicates existing facilities in the dwelling that are not otherwise available to the disabled resident solely because of his or her disability, shall be deemed to make the dwelling more accessible within the meaning and for the purposes of this section.",
     "(d) The exclusion provided by this section shall apply only to those improvements or features that specially adapt a dwelling accessibility by a severely and permanently disabled person. The value of any improvement, addition, or modification excluded pursuant to this section shall not include any other functional improvement, addition, or modification to the property unless it is merely incidental to the qualified improvements or features.",
     "(e) The exclusion provided by this section shall not apply to the construction of an entirely new dwelling.",
     "(f) The construction, installation, or modification, with regard to an existing building, for purposes of making the structure more accessible to a disabled person, shall be eligible for exclusion pursuant to this section only if the disabled person, or his or her spouse or legal guardian, submits to the assessor both of the following:",
     "(1) A statement signed by a licensed physician or surgeon, of appropriate specialty which certifies that the person is severely and permanently disabled as defined in subdivision (b), and identifies specific disability-related requirements necessitating accessibility improvements or features.",
     "(2) A statement that identifies the construction, installation, or modification that was in fact necessary to make the structure more accessible to the disabled person.",
     "(g) The assessor may charge a fee to the disabled person or his or her spouse or legal guardian sufficient to reimburse the assessor for the costs of processing and administering the statement required by subdivision (f).",
     "(h) This section shall apply to construction, installations, or modifications completed on or after June 6, 1990."]
  -- CA:74.5@RTC74.5.20113515
  | .strengthen =>
    ["(a) For purposes of subdivision (a) of Section 2 of Article XIIIA of the California Constitution, “newly constructed” and “new construction” does not include that portion of an existing structure that consists of the construction or reconstruction of seismic retrofitting components, as defined in this section.",
     "(b) For purposes of this section, all of the following apply:",
     "(1) “Seismic retrofitting components” means seismic retrofitting improvements and improvements utilizing earthquake hazard mitigation technologies.",
     "(2) “Seismic retrofitting improvements” means retrofitting or reconstruction of an existing building or structure, to abate falling hazards from structural or nonstructural components of any building or structure including, but not limited to, parapets, appendages, cornices, hanging objects, and building cladding that pose serious danger. “Seismic retrofitting improvements” also means either structural strengthening or providing the means necessary to resist seismic force levels that would otherwise be experienced by an existing building or structure during an earthquake, so as to significantly reduce hazards to life and safety while also providing for the substantially safe ingress and egress of building occupants during and immediately after an earthquake. “Seismic retrofitting improvements” does not include alterations, such as new plumbing, electrical, or other added finishing materials, made in addition to seismic-related work performed on an existing structure. “Seismic retrofitting” includes, but is not limited to, those items referenced in Appendix A of the International Existing Building Code of the International Code Council.",
     "(3) “Improvements utilizing earthquake hazard mitigation technologies” means improvements to existing buildings identified by a local government as being hazardous to life in the event of an earthquake. These improvements shall involve strategies for earthquake protection of structures. These improvements shall use technologies such as those referenced in Part 2 (commencing with Section 1.1.1.) of Title 24 of the California Building Code and similar seismic provisions in the International Building Code.",
     "(c) The property owner, primary contractor, civil or structural engineer, or architect shall certify to the building department those portions of the project that are seismic retrofitting components, as defined in this section. Upon completion of the project, the building department shall report to the county assessor the costs of the portions of the project that are seismic retrofitting components.",
     "(d) In order to receive the exclusion, the property owner shall notify the assessor prior to, or within 30 days of, completion of the project that he or she intends to claim the exclusion for seismic retrofitting components. The State Board of Equalization shall prescribe the manner and form for claiming the exclusion. All documents necessary to support the exclusion shall be filed by the property owner with the assessor not later than six months after the completion of the project.",
     "(e) The Legislature finds and declares that the reconstruction and improvement actions that were excluded from “newly constructed” and “new construction” by Chapter 1187 of the Statutes of 1983 meet the requirements of “construction or reconstruction of seismic retrofitting components on an existing structure,” as provided in the act that amended this subdivision. Therefore, a structure constructed of unreinforced masonry bearing wall construction that is receiving a 15-year new construction exclusion as provided by Chapter 1187 of the Statutes of 1983 on the operative date of this act shall continue to receive, pursuant to this section, an exclusion after the 15-year period expires, unless the property is purchased or changes ownership, in which case Chapter 2 (commencing with Section 60) applies."]
  -- CA:74.6@RTC74.6.20113516
  | .access =>
    ["(a) For purposes of paragraph (4) of subdivision (c) of Section 2 of Article XIIIA of the California Constitution, “newly constructed” and “new construction” does not include the construction, installation, removal, or modification of any portion or structural component of an existing building or structure to the extent that it is done for the purpose of making the building or structure more accessible to, or more usable by, a disabled person.",
     "(b) For the purposes of this section, “disabled person” means a person who suffers from a physical impairment that substantially limits one or more of that person’s major life activities.",
     "(c) The exclusion provided for in subdivision (a) shall apply to all buildings or structures except for those buildings or structures that qualify for the exclusion provided for in subdivision (a) of Section 74.3.",
     "(d) The exclusion provided for in this section does not apply to the construction of an entirely new building or structure, or to the construction of an entirely new addition to an existing building or structure.",
     "(e) For purposes of the exclusion provided for in subdivision (a), the property owner, primary contractor, civil engineer, or architect shall submit to the assessor a statement that shall identify those specific portions of the project that constitute construction, installation, removal, or modification improvements to the building or structure to make the building or structure more accessible to, or usable by, a disabled person.",
     "(f) For the purposes of the exclusion provided for in subdivision (a), the construction, improvement, modification, or alteration of an existing building or structure may include, but is not limited to, access ramps, widening of doorways and hallways, barrier removal, access modifications to restroom facilities, elevators, and any other accessibility modification of a building or structure that would cause it to meet or exceed the accessibility standards of the 1990 Americans with Disabilities Act (Public Law 101-336) and the most recent edition to the California Building Standards Code that is in effect on the date of the application for a building permit.",
     "(g) In order to receive the exclusion provided for in this section, the property owner shall notify the assessor prior to, or within 30 days of, completion of any project covered by this section that he or she intends to claim the exclusion for making improvements of the type specified in subdivision (a). The State Board of Equalization shall prescribe the manner and form for claiming the exclusion. All documents necessary to support the exclusion shall be filed by the property owner with the assessor not later than six months after the completion of the project.",
     "(h) This section applies to any construction, installation, removal, or modification completed on or after June 7, 1994."]
  -- CA:74.8@RTC74.8.201811
  | .catchRain =>
    ["(a) “Newly constructed” and “new construction” do not include the construction or addition of a rain water capture system.",
     "(b) For purposes of this section, “rain water capture system” means a facility designed to capture, retain, and store rain water flowing off a building rooftop or other manmade aboveground hard surface for subsequent onsite use.",
     "(c) (1) Notwithstanding any other law, for purposes of this section, “the construction or addition of a rain water capture system” includes the construction of a rain water capture system incorporated by the owner-builder in the initial construction of a new building that the owner-builder does not intend to occupy or use.",
     "(2) The exclusion provided by this section applies to the initial purchaser who purchased the new building from the owner-builder only if the owner-builder did not receive an exclusion pursuant to this section for the same rain water capture system and only if the initial purchaser purchased the new building prior to that building become subject to reassessment to the owner-builder, as described in subdivision (d) of Section 75.12.",
     "(d) This section shall be administered as follows:",
     "(1) The initial purchaser of the new building shall file a claim with the assessor and provide to the assessor any documents necessary to identify the value attributable to the rain water capture system included in the purchase price of the new building. The claim shall also identify the amount of any rebate for the rain water capture system provided to either the owner-builder or the initial purchaser.",
     "(2) The assessor shall evaluate the claim and determine the portion of the purchase price that is attributable to the rain water capture system. The assessor shall then reduce the new base year value established as a result of the change in ownership of the new building by an amount equal to the difference between the following two amounts:",
     "(A) That portion of the value of the new building attributable to the rain water capture system.",
     "(B) The total amount of all rebates, if any, described in paragraph (1) that were provided to either the owner-builder or the initial purchaser.",
     "(3) The extension of the new construction exclusion to the initial purchaser of a new constructed new building shall remain in effect only until there is a subsequent change in ownership of the new building.",
     "(e) This section applies to new construction completed on or after January 1, 2019.",
     "(f) This section shall remain in effect only until January 1, 2029, and as of that date is repealed."]
  -- CA:75@RTC75.19849461.5
  | .onlyThisChapter =>
    ["It is the intent of the Legislature in enacting this chapter to fully implement Article XIIIA of the California Constitution and to promote increased equity among taxpayers by enrolling and making adjustments of taxes resulting from changes in assessed value due to changes in ownership and completion of new construction at the time they occur. The Legislature finds and declares that under the law in effect prior to the enactment of this chapter, recognition of these increases is delayed from four to 16 months, which results in an unwarranted reduction of taxes for some taxpayers with a proportionate and inequitable shift of the tax burden to other taxpayers.",
     "It is also the intent of the Legislature that the provisions of this chapter shall be limited to assessments on the supplemental roll which are authorized by the provisions of this chapter and none of its provisions shall be applied, construed, or used as a basis for interpreting legislative intent when determining the effect of any other provision of this division. The Legislature finds and declares that the supplemental assessment system created by this chapter involves practical tax administration considerations which require unique solutions. Except as expressly provided in Article 2.5 (commencing with Section 75.18), these solutions are not appropriate to the general assessment of property under the provisions of Chapter 3 (commencing with Section 401) of Part 2 and the adoption of the supplemental roll assessment system is not intended to affect the valuation or assessment provisions applicable to the regular assessment roll."]
  -- CA:75.1@RTC75.1.1983498133
  | .additional =>
    ["Except where the context or the specific provisions of this chapter otherwise require, all of the following apply:",
     "(a) The definitions in this article govern the construction of this chapter.",
     "(b) The other provisions of this division apply to assessments made pursuant to this chapter.",
     "(c) The taxes due pursuant to this chapter are in addition to any other taxes due under this division."]
  -- CA:75.2@RTC75.2.1983498133
  | .presentRoll =>
    ["“Current roll” means the roll for the fiscal year during which the change in ownership occurs or the new construction is completed."]
  -- CA:75.3@RTC75.3.1983498133
  | .followingRoll =>
    ["“The roll being prepared” means the roll for the fiscal year following the fiscal year in which the change in ownership occurs or the new construction is completed."]
  -- CA:75.4@RTC75.4.198311021.5
  | .currentLevy =>
    ["“Current tax rate” means the tax rate applicable to the current roll, including any rate in excess of the limitation prescribed by subdivision (a) of Section 1 of Article XIIIA of the California Constitution."]
  -- CA:75.5@RTC75.5.20004061
  | .publicLeaseValue =>
    ["“Property” means and includes manufactured homes subject to taxation under Part 13 (commencing with Section 5800) and real property, other than the following:",
     "(a) Fixtures that are normally valued as a separate appraisal unit from a structure.",
     "(b) Newly created taxable possessory interests, established by month-to-month agreements in publicly owned real property, having a full cash value of fifty thousand dollars ($50,000) or less."]
  -- CA:75.6@RTC75.6.1983498133
  | .fiscal =>
    ["“Fiscal year” means a fiscal year beginning July 1 and ending June 30."]
  -- CA:75.7@RTC75.7.1983498133
  | .additionalRoll =>
    ["“Supplemental roll” means the roll prepared or amended in accordance with the provisions of this chapter and containing properties which have changed ownership or had new construction completed."]
  -- CA:75.8@RTC75.8.1983498133
  | .eventValue =>
    ["“New base year value” means the full cash value of property on the date it changes ownership or of new construction on the date it is completed."]
  -- CA:75.9@RTC75.9.19874981
  | .oldTaxableValue =>
    ["“Taxable value” means the base year full value adjusted for any given lien date as required by law or the full cash value for the same date, whichever is less. In the case of real property which, prior to the date of the change in ownership or completion of new construction, was assessed by the board pursuant to Section 19 of Article XIII of the California Constitution, “taxable value” means that portion of the state-assessed value determined by the board to be properly allocable to the property which is subject to the supplemental assessment."]
  -- CA:75.10@RTC75.10.19979407
  | .newAppraisal =>
    ["(a) Commencing with the 1983–84 assessment year and each assessment year thereafter, whenever a change in ownership occurs or new construction resulting from actual physical new construction on the site is completed, the assessor shall appraise the property changing ownership or the new construction at its full cash value (except as provided in Section 68 and subdivision (b) of this section) on the date the change in ownership occurs or the new construction is completed. The value so determined shall be the new base year value of the property or the new construction.",
     "(b) For purposes of this chapter, “actual physical new construction” includes the removal of a structure from land. The new base year value of the remaining property (after the removal of the structure) shall be determined in the same manner as provided in subdivision (b) of Section 51.",
     "(c) For purposes of this section, “actual physical new construction” includes the discovery of previously unknown reserves of oil or gas."]
  -- CA:75.12@RTC75.12.20136073
  | .deemedComplete =>
    ["(a) For the purposes of this chapter, new construction shall be deemed completed on the earliest of the following dates:",
     "(1) (A) The date upon which the new construction is available for use by the owner, unless the owner does not intend to occupy or use the property. The owner shall notify the assessor prior to, or within 30 days of, the date of commencement of construction that he or she does not intend to occupy or use the property. If the owner does not notify the assessor as provided in this subdivision, the date shall be conclusively presumed to be the date of completion.",
     "(B) Notwithstanding subparagraph (A), an owner is not required to provide the notice described in subparagraph (A) and it is rebuttably presumed that a supplemental assessment is not required on property described in clauses (i) to (iii), inclusive, if the owner’s property meets all of the following conditions:",
     "(i) The property is subdivided into five or more parcels in accordance with the Subdivision Map Act (Division 2 (commencing with Section 66410) of Title 7 of the Government Code), or any successor to that law.",
     "(ii) A map describing the parcels has been recorded.",
     "(iii) Zoning regulations that are applicable to the parcels or building permits for the parcels require that, except for parcels dedicated for public use, single-family residences will be constructed on the parcels.",
     "(2) If the owner does not intend to occupy or use the property, the date the property is occupied or used with the owner’s consent.",
     "(3) If the property cannot be functionally used or occupied on the date it is available for use considering the type of property and any special facts and circumstances affecting use or occupancy, the date the property can be functionally used or occupied.",
     "(b) For the purposes of this section:",
     "(1) “Occupy or use” means the occupancy or use by the owner, including the rental or lease of the property, except as provided in paragraph (2).",
     "(2) Property shall not be considered occupied or used by the owner or with the owner’s consent if the occupancy or use is incidental to an offer for a change of ownership, including, but not limited to, use of the property as a model home.",
     "(c) The board, after consultation with the California Assessors’ Association, shall adopt rules and regulations defining the date of completion of new construction in accordance with this section. The rules and regulations shall not define the date of completion in a manner that the date of completion of all new construction is postponed until the following lien date.",
     "(d) Nothing in this section shall preclude the reassessment of that property on the assessment roll for January 1 following the date of completion.",
     "(e) The owner of any property who notifies the assessor pursuant to subparagraph (A) of paragraph (1) of subdivision (a) that he or she does not intend to occupy or use the property and the owner of any property that meets all of the conditions under subparagraph (B) of paragraph (1) of subdivision (a) shall notify the assessor within 45 days of the earliest date that any of the following occur:",
     "(1) The property changes ownership pursuant to an unrecorded contract of sale.",
     "(2) The property is leased or rented.",
     "(3) The property is occupied or used by the owner for any purpose other than provided in subdivision (b).",
     "(4) The property is occupied or used with the owner’s consent for any purpose other than provided in subdivision (b).",
     "(f) The failure to provide the assessor the notice required by subdivision (e), whether requested or not, shall result in a penalty in the amount specified in Section 482."]
  -- CA:75.13@RTC75.13.19849466
  | .notAnEscape =>
    ["Any supplemental assessment shall not be deemed to be an escaped assessment subject to Section 4837.5."]
  -- CA:75.14@RTC75.14.198311025
  | .articleXIIIA =>
    ["A supplemental assessment pursuant to this chapter shall not be made for any property not subject to the assessment limitations of Article XIIIA of the California Constitution. All property subject to the assessment limitations of Article XIIIA of the California Constitution shall be subject to the provisions of this chapter, except as otherwise provided in this article."]
  -- CA:75.15@RTC75.15.19954993
  | .separateFixtures =>
    ["(a) For fixtures, other than fixtures that are included in a change in ownership or that are included in a structure and are assessed at the completion of the new construction of a structure pursuant to Section 75.12, taxpayers shall report to the assessor once each year at the time the annual property statement is due, on the fixtures added to real property and fixtures removed from real property, the dates of those additions and removals, and the cost of each in the applicable period as follows:",
     "(1) In 1997, the prior 10-month period from March 1 to January 1.",
     "(2) In 1998 and each year thereafter, the prior 12-month period from January 1 to January 1.",
     "This reporting requirement shall not apply to fixtures added or removed on or after the first day of the month following the effective date of the act adding this sentence to this subdivision. One supplemental tax bill shall be prepared for those fixtures based on the cost of the fixtures added and subtracted from real property, the date of each addition or subtraction, and the appropriate tax rate computed pursuant to Section 75.41.",
     "The taxes due from the resulting tax bill shall be collected in the same manner and at the same times as other supplemental tax bills mailed on the same date.",
     "(b) For the purposes of the supplemental roll, taxpayers shall report pursuant to this section only those fixtures which are taxable on the supplemental roll.",
     "(c) This section shall become operative on March 1, 1987."]
  -- CA:75.20@RTC75.20.198311026
  | .beforeAnyChange =>
    ["A supplemental assessment pursuant to this chapter shall not affect an exemption which had been granted the property for either the current roll or the roll being prepared."]
  -- CA:75.21@RTC75.21.2025722
  | .addedExemption =>
    ["(a) Exemptions shall be applied to the amount of the supplemental assessment, provided that the property is not receiving any other exemption on either the current roll or the roll being prepared except as provided for in subdivision (b), that the assessee is eligible for the exemption, and that, in those instances in which the provisions of this division require the filing of a claim for the exemption, the assessee makes a claim for the exemption.",
     "(b) If the property received an exemption on the current roll or the roll being prepared and the assessee on the supplemental roll is eligible for an exemption and, in those instances in which the provisions of this division require the filing of a claim for the exemption, the assessee makes a claim for an exemption of a greater amount, then the difference in the amount between the two exemptions shall be applied to the supplemental assessment.",
     "(c) In those instances in which the provisions of this division require the filing of a claim for the exemption, except as provided in subdivision (d), (e), or (f), any person claiming to be eligible for an exemption to be applied against the amount of the supplemental assessment shall file a claim or an amendment to a current claim, in that form as prescribed by the board, on or before the 30th day following the date of notice of the supplemental assessment, in order to receive a 100-percent exemption.",
     "(1) With respect to property as to which the college, cemetery, church, religious, exhibition, veterans’ organization, free public libraries, free museums, or welfare exemption was available, but for which a timely application for exemption was not filed, the following amounts shall be canceled or refunded:",
     "(A) Ninety percent of any tax or penalty or interest thereon, or any amount of tax or penalty or interest thereon exceeding two hundred fifty dollars ($250) in total amount, whichever is greater, for each supplemental assessment, provided that an appropriate application for exemption is filed on or before the date on which the first installment of taxes on the supplemental tax bill becomes delinquent, as provided by Section 75.52.",
     "(B) Eighty-five percent of any tax or penalty or interest thereon, or any amount of tax or penalty or interest thereon exceeding two hundred fifty dollars ($250) in total amount, whichever is greater, for each supplemental assessment, if an appropriate application for exemption is thereafter filed.",
     "(2) With respect to property as to which the welfare exemption or veterans’ organization exemption was available, all provisions of Section 254.5, other than the specified dates for the filing of affidavits and other acts, are applicable to this section.",
     "(3) With respect to property as to which the veterans’ or homeowners’ exemption was available, but for which a timely application for exemption was not filed, that portion of tax attributable to 80 percent of the amount of exemption available shall be canceled or refunded, provided that an appropriate application for exemption is filed on or before the date on which the first installment of taxes on the supplemental tax bill becomes delinquent, as provided by Section 75.52.",
     "(4) With respect to property as to which the disabled veterans’ exemption was available, but for which a timely application for exemption was not filed, that portion of tax attributable to 90 percent of the amount of exemption available shall be canceled or refunded, provided that an appropriate application for exemption is filed on or before the date on which the first installment of taxes on the supplemental tax bill becomes delinquent, as provided by Section 75.52. If an appropriate application for exemption is thereafter filed, 85 percent of the amount of the exemption available shall be canceled or refunded.",
     "(5) With respect to property as to which any other exemption was available, but for which a timely application for exemption was not filed, the following amounts shall be canceled or refunded:",
     "(A) Ninety percent of any tax or penalty or interest thereon, provided that an appropriate application for exemption is filed on or before the date on which the first installment of taxes on the supplemental tax bill becomes delinquent, as provided by Section 75.52.",
     "(B) Eighty-five percent of any tax or penalty or interest thereon, or any amount of tax or penalty or interest thereon exceeding two hundred fifty dollars ($250) in total amount, whichever is greater, for each supplemental assessment, if an appropriate application for exemption is thereafter filed.",
     "Other provisions of this division pertaining to the late filing of claims for exemption do not apply to assessments made pursuant to this chapter.",
     "(d) For purposes of this section, any claim for the homeowners’ exemption, veterans’ exemption, or disabled veterans’ exemption previously filed by the owner of a dwelling, granted and in effect, constitutes the claim or claims for that exemption required in this section. In the event that a claim for the homeowners’ exemption, veterans’ exemption, or disabled veterans’ exemption is not in effect, a claim for any of those exemptions for a single supplemental assessment for a change in ownership or new construction occurring on or after June 1, up to and including December 31, shall apply to that assessment; a claim for any of those exemptions for the two supplemental assessments for a change in ownership or new construction occurring on or after January 1, up to and including May 31, one for the current fiscal year and one for the following fiscal year, shall apply to those assessments. In either case, if granted, the claim shall remain in effect until title to the property changes, the owner does not occupy the home as their principal place of residence on the lien date, or the property is otherwise ineligible pursuant to Section 205, 205.5, or 218.",
     "(e) Notwithstanding subdivision (c), an additional exemption claim may not be required to be filed until the next succeeding lien date in the case in which a supplemental assessment results from the completion of new construction on property that has previously been granted exemption on either the current roll or the roll being prepared.",
     "(f) (1) Notwithstanding subdivision (c), an additional exemption claim is not required to be filed in the instance where a supplemental assessment results from a change in ownership of property where the purchaser of the property owns and uses or uses, as the case may be, other property that has been granted the college, public school, cemetery, church, religious, exhibition, veterans’ organization, free public libraries, free museums, or welfare exemption on either the current roll or the roll being prepared and the property purchased is put to the same use.",
     "(2) In all other instances where a supplemental assessment results from a change in ownership of property, an application for exemption shall be filed pursuant to the provisions of subdivision (c)."]
  -- CA:75.22@RTC75.22.19849467
  | .localEligibility =>
    ["A property shall be eligible for exemption from the supplemental assessment if the person claiming the exemption meets the qualifications for the exemption established by this part no later than 90 days after the date of the change in ownership or the completion of new construction."]
  -- CA:75.24@RTC75.24.20082011
  | .charityDeadline =>
    ["(a) Notwithstanding Section 75.22, a property shall be eligible for exemption from the supplemental assessment if the organization claiming the exemption is a qualified organization and meets the qualifications for the exemption established by this part no later than 180 days after the date of the change in ownership or the completion of new construction.",
     "(b) For purposes of this section, “qualified organization” means an organization that qualifies as an exempt organization under Section 501(c)(3) of the Internal Revenue Code."]
  -- CA:75.11@RTC75.11.20196692
  | .netEnrollment =>
    ["(a) If the change in ownership occurs or the new construction is completed on or after January 1 but on or before May 31, then there shall be two supplemental assessments placed on the supplemental roll. The first supplemental assessment shall be the difference between the new base year value and the taxable value on the current roll. In the case of a change in ownership of the full interest in the real property, the second supplemental assessment shall be the difference between the new base year value and the taxable value to be enrolled on the roll being prepared. If the change in ownership is of only a partial interest in the real property, the second supplemental assessment shall be the difference between the sum of the new base year value of the portion transferred plus the taxable value on the roll being prepared of the remainder of the property and the taxable value on the roll being prepared of the whole property. For new construction, the second supplemental assessment shall be the value change due to the new construction.",
     "(b) If the change in ownership occurs or the new construction is completed on or after June 1 but before the succeeding January 1, then the supplemental assessment placed on the supplemental roll shall be the difference between the new base year value and the taxable value on the current roll.",
     "(c) If there are multiple changes in ownership or multiple completions of new construction, or both, with respect to the same real property during the same assessment year, then there shall be a net supplemental assessment placed on the supplemental roll, in addition to the assessment pursuant to subdivision (a) or (b). The net supplemental assessment shall be the most recent new base year value less the sum of (1) the previous entry or entries placed on the supplemental roll computed pursuant to subdivision (a) or (b), and (2) the corresponding taxable value on the current roll or the taxable value to be entered on the roll being prepared, or both, depending on the date or dates the change of ownership occurs or new construction is completed as specified in subdivisions (a) and (b).",
     "(d) No supplemental assessment authorized by this section shall be valid, or have any force or effect, unless it is placed on the supplemental roll on or before the applicable date specified in paragraph (1), (2), (3), or (4), as follows:",
     "(1) The fourth July 1 following the July 1 of the assessment year in which the event giving rise to the supplemental assessment occurred.",
     "(2) The eighth July 1 following the July 1 of the assessment year in which the event giving rise to the supplemental assessment occurred, if the penalty provided for in Section 504 is added to the assessment.",
     "(3) The eighth July 1 following the July 1 of the assessment year in which the event giving rise to the supplemental assessment occurred, if the change in ownership was unrecorded and a change in ownership statement required by Section 480 or preliminary change in ownership report, as required by Section 480.3, was not timely filed.",
     "(4) Notwithstanding any other law, in the case where property that is owned by a community land trust and was previously exempt pursuant to Section 214.18 becomes subject to taxation pursuant to subdivision (d) of that section, any assessment made in the amount of an exemption, or that portion of the exemption, previously allowed pursuant to Section 214.18 shall be made within five years of the lien date following the date on which the property becomes subject to taxation.",
     "(5) Notwithstanding paragraphs (1), (2), (3), and (4), there shall be no limitation period on making a supplemental assessment, if the penalty provided for in Section 503 is added to the assessment.",
     "For the purposes of this subdivision, “assessment year” means the period beginning annually as of 12:01 a.m. on the first day of January and ending immediately prior to the succeeding first day of January.",
     "(e) If, before the expiration of the applicable period specified in subdivision (d) for making a supplemental assessment, the taxpayer and the assessor agree in writing to extend the period for making a supplemental assessment, correction, or claim for refund, a supplemental assessment may be made at any time prior to the expiration of that extended period. The extended period may be further extended by successive written agreements entered into prior to the expiration of the most recent extension."]
  -- CA:75.41@RTC75.41.1996108711
  | .supplementDue =>
    ["(a) The auditor shall apply the current year’s tax rate, as defined in Section 75.4, to the supplemental assessment or assessments, computing the amount of taxes that would be due for a full year. If the tax rate for the “roll being prepared” is known, the rate may be used with respect to the fiscal year to which it applies, rather than the current year’s tax rate as defined in Section 75.4. If the tax rate for the “roll being prepared” is not known, the current year’s tax rate as defined in Section 75.4 shall be used. For property on the supplemental roll, the taxes due shall be computed in two equal installments.",
     "(b) The taxes due shall be adjusted by a proration factor to reflect the portion of the tax year remaining as determined by the date on which the change in ownership occurred or the new construction was completed. In computing the portion of the tax year remaining, the change in ownership or completion of new construction shall be presumed to have occurred on the first day of the month following the date on which change in ownership or completion of new construction occurred.",
     "(c) (1) If the presumed date specified in subdivision (b) is February 1, the taxes on the supplemental assessment for the current roll shall be multiplied by 0.42, and the taxes on the supplemental assessment for the roll being prepared shall be multiplied by 1.00.",
     "(2) If the presumed date specified in subdivision (b) is March 1, the taxes on the supplemental assessment for the current roll shall be multiplied by 0.33, and the taxes on the supplemental assessment for the roll being prepared shall be multiplied by 1.00.",
     "(3) If the presumed date specified in subdivision (b) is April 1, the taxes on the supplemental assessment for the current roll shall be multiplied by 0.25, and the taxes on the supplemental assessment for the roll being prepared shall be multiplied by 1.00.",
     "(4) If the presumed date specified in subdivision (b) is May 1, the taxes on the supplemental assessment for the current roll shall be multiplied by 0.17, and the taxes on the supplemental assessment for the roll being prepared shall be multiplied by 1.00.",
     "(5) If the presumed date specified in subdivision (b) is June 1, the taxes on the supplemental assessment for the current roll shall be multiplied by 0.08, and the taxes on the supplemental assessment for the roll being prepared shall be multiplied by 1.00.",
     "(6) If the presumed date specified in subdivision (b) is July 1, no supplemental assessment shall be made on the current roll, and the taxes on the supplemental assessment for the roll being prepared shall be multiplied by 1.00.",
     "(7) If the presumed date specified in subdivision (b) is on or after August 1, and on or before January 1, the following table of factors shall be used:",
     "| The taxes on the supplemental If the presumed | assessment on the current date is: | roll shall be multiplied by: August 1 | 0.92 September 1 | 0.83 October 1 | 0.75 November 1 | 0.67 December 1 | 0.58 January 1 | 0.50",
     "(d) After computing the supplemental taxes due, if the total is twenty dollars ($20) or less, the auditor may cancel the amount as provided by Section 4986.8.",
     "(e) If the supplemental assessment is a negative amount, the auditor shall follow the procedures of this section to determine the amount of refund to which the assessee may be entitled."]
  -- CA:4986.8@RTC4986.8.199552714
  | .collectionCost =>
    ["(a) On recommendation of the tax collector, the auditor may cancel any tax bill if the amount is so small as not to justify the cost of collection.",
     "(b) Any penalties, costs, fees, or special assessments, excluding improvement bonds, that are the result of nonpayment of any tax bill which is canceled pursuant to this section may also be canceled."]
  -- CA:75.55@RTC75.55.20027757
  | .smallOrdinance =>
    ["(a) A county board of supervisors may, by ordinance, provide for the cancellation of any supplemental tax bill in which the amount of taxes to be billed is less than the cost of assessing and collecting them. In no event shall any supplemental tax bill be canceled pursuant to this subdivision if the amount of taxes on that bill exceeds fifty dollars ($50).",
     "(b) Except where a county board of supervisors has adopted an ordinance pursuant to subdivision (a), a county board of supervisors may, by ordinance, provide for the cancellation by the assessor of any supplemental assessment where that assessment would result in an amount of taxes due which is less than the cost of assessing and collecting them. In no event shall any supplemental assessment be canceled pursuant to this subdivision if the amount of taxes resulting from that supplemental assessment would exceed fifty dollars ($50).",
     "(c) Notwithstanding this section, no taxable real property shall be exempt from property taxes assessed on the lien date, as provided in Section 2192, unless the property is otherwise exempt under this division."]
  -- CA:75.31@RTC75.31.20101851
  | .valuationNotice =>
    ["(a) Whenever the assessor has determined a new base year value as provided in Section 75.10, the assessor shall send a notice to the assessee showing the following:",
     "(1) The new base year value of the property that has changed ownership, or the new base year value of the completed new construction that shall be added to the existing taxable value of the remainder of the property.",
     "(2) The taxable value appearing on the current roll, and if the change in ownership or completion of new construction occurred between January 1 and May 31, the taxable value on the roll being prepared.",
     "(3) The date of the change in ownership or completion of new construction.",
     "(4) The amount of the supplemental assessments.",
     "(5) The exempt amount, if any, on the current roll or the roll being prepared.",
     "(6) The date the notice was mailed.",
     "(7) A statement that the supplemental assessment was determined in accordance with Article XIIIA of the California Constitution that generally requires reappraisal of property whenever a change in ownership occurs or property is newly constructed.",
     "(8) Any other information which the board may prescribe.",
     "(b) In addition to the information specified in subdivision (a), the notice shall inform the assessee of the procedure for filing a claim for exemption that is to be filed within 30 days of the date of the notice.",
     "(c) (1) The notice shall advise the assessee of the right to an informal review and the right to appeal the supplemental assessment, and, unless subject to paragraph (2) or (3), that the appeal shall be filed within 60 days of the date of mailing printed on the notice or the postmark date therefor, whichever is later. For the purposes of equalization proceedings, the supplemental assessment shall be considered an assessment made outside of the regular assessment period as provided in Section 1605.",
     "(2) For counties in which the board of supervisors has adopted the provisions of subdivision (c) of Section 1605, and the County of Los Angeles, the notice shall advise the assessee of the right to appeal the supplemental assessment, and that the appeal shall, except as provided in paragraph (3), be filed within 60 days of the date of mailing printed on the tax bill or the postmark date therefor, whichever is later. For the purposes of equalization proceedings, the supplemental assessment shall be considered an assessment made outside of the regular assessment period as provided in Section 1605.",
     "(3) (A) If the taxpayer does not receive a notice in accordance with paragraph (1) at least 15 days prior to the deadline to file the application described in Section 1603, the affected party or his or her agent may file an application within 60 days of the date of mailing printed on the tax bill or the postmark thereof, whichever is later, along with an affidavit declaring under penalty of perjury that the notice was not timely received.",
     "(B) Notwithstanding any other provision of this subdivision, an application for reduction in a supplemental assessment may be filed within 12 months following the month in which the assessee is notified of that assessment, if the affected party or his or her agent and the assessor stipulate that there is an error in assessment as the result of the exercise of the assessor’s judgment in determining the full cash value of the property and a written stipulation as to the full cash value and the assessed value is filed in accordance with Section 1607.",
     "(d) The notice shall advise the assessee of both of the following:",
     "(1) The requirements, procedures, and deadlines with respect to an application for the reduction of a base year value pursuant to Section 80, or the reduction of an assessment pursuant to Section 1603.",
     "(2) The criteria under Section 51 for the determination of taxable value, and the requirement of Section 1602 that the custodial officer of the local roll make the roll, or a copy thereof, available for inspection by all interested parties during regular office hours.",
     "(e) The notice shall advise the assessee that if the supplemental assessment is a negative amount the auditor shall make a refund of a portion of taxes paid on assessments made on the current roll, or the roll being prepared, or both.",
     "(f) The notice shall be furnished by the assessor to the assessee by regular United States mail directed to the assessee at the assessee’s latest address known to the assessor. The assessor may choose to accept a written request from the assessee to provide the information by electronic mail in lieu of by regular United States mail.",
     "(g) The notice given by the assessor under this section shall be on a form approved by the State Board of Equalization."]
  -- CA:75.32@RTC75.32.198494610
  | .missedMail =>
    ["The failure of the assessee to receive a notice required by Section 75. 31 shall not affect the validity of any assessment or the validity of any taxes levied pursuant to this chapter."]
  -- CA:75.40@RTC75.40.198494611
  | .toAuditor =>
    ["When the period for claiming exemption has expired, and any exemptions have been processed, the assessor shall transmit the supplemental assessment to the auditor including the following information:",
     "(a) Name and address, if known, of the assessee.",
     "(b) The parcel number or legal description of the property.",
     "(c) The tax rate area in which the property is located.",
     "(d) The new base year value of the property with the value for the land separated from the value for improvements.",
     "(e) The value of the property on the current roll, or the roll being prepared, or both.",
     "(f) The exemption applicable, if any.",
     "(g) The net supplemental assessment after exemption.",
     "(h) The date of the change of ownership or completion of new construction."]
  -- CA:75.42@RTC75.42.198494613
  | .registerCharge =>
    ["The information transmitted to the auditor by the assessor, together with the extended taxes due, or extension of the refund, shall be enrolled on the supplemental roll."]
  -- CA:75.43@RTC75.43.19866083
  | .negativePay =>
    ["(a) If a refund is due the assessee, the auditor shall make the refund within 90 days of the date of enrollment of the negative assessment on the supplemental roll. Refunds shall be made from taxes collected on assessments made on the supplemental roll.",
     "(b) If the refund is not made as provided in subdivision (a), interest shall be paid at a rate provided by Section 5151, computed from a date 30 days after the date of enrollment of the negative assessment to the date the refund is mailed when the interest is ten dollars ($10) or more on amounts refunded under Section 5096.",
     "(c) Refunds made under this chapter shall be limited to the amount by which the tax, penalty, or interest paid exceeds the amount of tax, penalty, or interest which is lawfully due and owing based upon the new base year value."]
  -- CA:75.50@RTC75.50.198494616
  | .collectorCharged =>
    ["The auditor shall transmit supplemental assessments entered on the supplemental roll to the tax collector for preparation of supplemental tax bills, and charge the tax collector with the taxes extended thereon."]
  -- CA:75.51@RTC75.51.20027756
  | .sendDisclosures =>
    ["The tax collector shall mail or electronically transmit a supplemental tax bill to the assessee, including the following information either on the bill or in a separate statement accompanying the bill:",
     "(a) The information supplied by the assessor to the auditor pursuant to Section 75.40.",
     "(b) The amount of the supplemental taxes due.",
     "(c) The date the notice is mailed.",
     "(d) The date on which the taxes will become delinquent and the penalties for delinquency.",
     "(e) A statement that the supplemental taxes were determined in accordance with Article XIIIA of the California Constitution which generally requires reappraisal of property whenever a change in ownership occurs or property is newly constructed.",
     "(f) The tax rates or the dollar amounts of taxes levied by each revenue district and taxing agency on the property covered by the tax bill.",
     "(g) All of the following:",
     "(1) Information specifying that if the taxpayer disagrees with a change in the assessed value as shown on the tax bill, the taxpayer has the right to an informal assessment review by contacting the assessor’s office.",
     "(2) (A) Except as provided in subparagraph (B), information specifying that if the taxpayer and the assessor are unable to agree on proper assessed value pursuant to an informal assessment review, the taxpayer has the right to file an application for reduction in assessment for the following year with the county board of equalization or the assessment appeals board, as applicable, and the time period during which the application will be accepted.",
     "(B) For counties in which the board of supervisors has adopted the provisions of subdivision (c) of Section 1605, information advising that the assessee has a right to appeal the supplemental assessment, and that the appeal is required to be filed within 60 days of the date of the mailing or electronic transmittal of the tax bill. For the purposes of equalization proceedings, the supplemental assessment shall be considered an assessment made outside of the regular assessment period as provided in Section 1605.",
     "(3) The address of the clerk of the county board of equalization or the assessment appeals board, as applicable, at which forms for an application for reduction may be obtained."]
  -- CA:75.52@RTC75.52.20073402
  | .afterFive =>
    ["(a) Taxes on the supplemental bill are due on the date mailed and shall become delinquent as follows:",
     "(1) If the bill is mailed within the months of July through October, the first installment shall become delinquent at 5 p.m. on December 10 of the same year. The second installment shall become delinquent at 5 p.m. on April 10 of the next year.",
     "(2) If the bill is mailed within the months of November through June, the first installment shall become delinquent at 5 p.m. on the last day of the month following the month in which the bill is mailed. The second installment shall become delinquent at 5 p.m. on the last day of the fourth calendar month following the date the first installment is delinquent.",
     "(b) If the taxes due are not paid on or before the date and time they become delinquent, a penalty of 10 percent shall attach to them.",
     "(c) The cost enumerated in Section 2621 shall be collected after the second installment is delinquent.",
     "(d) If a delinquent date specified in subdivision (a) falls on a Saturday, Sunday, or legal holiday, the time of delinquency is at 5 p.m. or at the close of business, whichever is later, on the next following business day. If the board of supervisors, by adoption of an ordinance or resolution, closes the county’s offices for business prior to the time of delinquency on the “next business day” or for that whole day, that day shall be considered a legal holiday for purposes of this section.",
     "(e) (1) The penalty imposed for delinquent taxes as provided by this article shall be canceled if the assessee or fee owner demonstrates to the tax collector that the delinquency is due to the tax collector’s failure to mail or electronically transmit the tax bill to the address provided on the tax roll or electronic address provided and authorized by the taxpayer or fee owner to the tax collector. Penalties imposed may be canceled if the board of supervisors, upon recommendation of the tax collector, has authorized the tax collector to establish, and the tax collector has so established, specific procedures for the consideration of penalty cancellations. Those procedures may provide that penalties imposed may be canceled by resolution of the county board of supervisors upon the recommendation of the tax collector if the assessee or fee owner demonstrate to the tax collector that the delinquency is due to the county’s failure to send a notice of taxes to the owner of property acquired after the lien date on the secured roll, provided payment of the amount of taxes due, minus any penalties and costs, is made no later than June 30 of the fiscal year in which the property owner is named as the assessee for taxes coming due.",
     "(2) With respect to a late, amended, or corrected tax bill, the penalties imposed for delinquent taxes shall be canceled if the tax amount is paid within 30 days following the date that bill is mailed or electronically transmitted.",
     "(3) Under no circumstance shall a taxpayer have fewer than 30 days to pay without penalty."]
  -- CA:2621@RTC2621.20224512
  | .secondCost =>
    ["After the second installment of taxes on the secured roll is delinquent, the tax collector shall collect a cost of up to fifty-five dollars ($55), but no more than the actual cost, for preparing the delinquent tax records and giving notice of delinquency on each separate valuation on the secured roll of:",
     "(a) Real property, except possessory interests.",
     "(b) Possessory interests.",
     "(c) Personal property cross-secured to real property.",
     "The cost shall be collected even though the property appears on the roll due to a special assessment and no valuation of the property is given."]
  -- CA:75.53@RTC75.53.198614205
  | .lienDefault =>
    ["If all delinquent amounts which are a lien on real property are not paid in full by the time fixed in the publication of the notice of impending default for failure to pay real property taxes next following the date of delinquency of the second installment of the supplemental taxes, the property shall be subject to the provisions of Section 3436."]
  -- CA:3436@RTC3436.199252323
  | .julyDefault =>
    ["At 12:01 a.m. on July 1, the taxes, assessments, penalties, and costs on real property except tax-defaulted property and possessory interests, which have not been paid shall by operation of law be declared in default."]
  -- CA:75.54@RTC75.54.19968007
  | .splitLevy =>
    ["(a) Taxes on the supplemental roll become a lien against the real property on the date of the change in ownership or completion of new construction unless by other provisions of law the taxes are not a lien on real property.",
     "(b) With respect to taxes that are not a lien on real property that have become delinquent on the supplemental roll, the tax collector may use the procedures applicable to the collection of delinquent taxes on the unsecured roll for collection of the tax. If taxes that are not a lien on real property remain unpaid at the time set for declaration of tax default, following a delinquency in the payment of the second installment of the taxes, the taxes and any penalties and costs thereon shall be transferred to the unsecured roll for collection.",
     "(c) Notwithstanding subdivision (a), in the event there is a subsequent change in ownership following an initial change in ownership or completion of new construction, that occurs before the mailing of the supplemental tax billing attributable to the initial change in ownership or completion of new construction, then the lien for supplemental taxes is extinguished and that portion of the supplemental assessment attributable to the assessee from the date of the initial change in ownership or completion of new construction to the date of the subsequent change in ownership shall be entered on the unsecured roll or on the supplemental roll as an unsecured assessment in the name of the person who would have been the assessee if the additional change in ownership had not occurred, and thereafter that portion of the tax shall be treated and collected like other taxes on the unsecured roll. The remaining portion of the supplemental tax attributable to the initial change in ownership becomes a lien against the real property on the date of the subsequent change in ownership which lien shall also secure any increase or decrease in supplemental taxes resulting from the determination of the new base year value required to be made following the subsequent change in ownership.",
     "(d) In lieu of determining, as provided in subdivision (c), the portion of the supplemental assessment attributable to the person who would have been the assessee if the additional change in ownership had not occurred, a county may elect to compute that portion of the supplemental assessment attributable to the assessee from the first day of the month following the date of the initial change in ownership or completion of new construction to the date of the subsequent change in ownership."]
  -- CA:75.60@RTC75.60.1996108712
  | .reserveFive =>
    ["(a) Notwithstanding any other provision of law, the board of supervisors of an eligible county or city and county, upon the adoption of a method identifying the actual administrative costs associated with the supplemental assessment roll, may direct the county auditor to allocate to the county or city and county, prior to the allocation of property tax revenues pursuant to Chapter 6 (commencing with Section 95) and prior to the allocation made pursuant to Section 75.70, an amount equal to the actual administrative costs, but not to exceed 5 percent of the revenues that have been collected on or after January 1, 1987, due to the assessments under this chapter. Those revenues shall be used solely for the purpose of administration of this chapter, regardless of the date those costs are incurred.",
     "(b) For purposes of this section:",
     "(1) “Actual administrative costs” includes only those direct costs for administration, data processing, collection, and appeal that are incurred by county auditors, assessors, and tax collectors. “Actual administrative costs” also includes those indirect costs for administration, data processing, collections, and appeal that are incurred by county auditors, assessors, and tax collectors and are allowed by state and federal audit standards pursuant to the A-87 Cost Allocation Program.",
     "(2) “Eligible county or city and county” means a county or city and county that has been certified by the State Board of Equalization as an eligible county or city and county. The State Board of Equalization shall certify a county or city and county as an eligible county or city and county only if both of the following are determined to exist:",
     "(A) The average assessment level in the county or city and county is at least 95 percent of the assessment level required by statute, as determined by the board’s most recent survey of that county or city and county performed pursuant to Section 15640 of the Government Code.",
     "(B) For any survey of a county assessment roll for the 1996–97 fiscal year and each fiscal year thereafter, the sum of the absolute values of the differences from the statutorily required assessment level described in subparagraph (A) does not exceed 7.5 percent of the total amount of the county’s or city and county’s statutorily required assessed value, as determined pursuant to the board’s survey described in subparagraph (A).",
     "(3) Each certification of a county or city and county shall be valid only until the next survey made by the board. If a county or city and county has been certified following a survey that includes a sampling of assessments, the board may continue to certify that county or city and county following a survey that does not include sampling if the board finds in the survey conducted without sampling that there are no significant assessment problems in the county or city and county. The board shall, by regulation, define “significant assessment problems” for purposes of this section, and that definition shall include objective standards to measure performance. If the board finds in the survey conducted without sampling that significant assessment problems exist, the board shall conduct a sampling of assessments in that county or city and county to determine if it is an eligible county or city and county. If a county or city and county is not certified by the board, it may request a new survey in advance of the regularly scheduled survey, provided that it agrees to pay for the cost of the survey."]
  -- CA:75.65@RTC75.65.19848461
  | .initialRollGrant =>
    ["(a) There is hereby appropriated from the General Fund to the Supplemental Roll Administrative Cost Fund (hereafter referred to as “the fund”), which is hereby created, the sum of ten million seventy-five thousand four hundred ninety dollars ($10,075,490).",
     "(b) Money in the fund shall be allocated to counties to pay for the costs of administering this chapter in the 1983–84 fiscal year, where such costs are in excess of the amount of property tax revenue allocated for administrative costs pursuant to Section 75.60.",
     "(c) The Controller shall allocate those funds upon certification by the board and the Department of Finance that the claim by the county for reimbursement of excess administrative cost is predicated on prudent administrative practice and does not incorporate expenses which are not essential to the administration of this chapter.",
     "(d) Counties may submit claims for reimbursement for excess administrative costs of administering the provisions of this chapter to the board no later than January 15, 1984. The board shall review those claims and forward them with recommendations to the Department of Finance by March 1, 1984. If approved by the Department of Finance, the claim shall be submitted to the Controller for payment from the fund. The claim shall be paid no later than April 15, 1984.",
     "(e) The Department of Finance shall develop guidelines for county claims pursuant to this article, which shall be developed in consultation with the board and with representatives of county assessors, county auditors and county tax collectors. The guidelines shall be issued by December 1, 1983."]
  -- CA:75.66@RTC75.66.1983110216.5
  | .initialOnly =>
    ["It is the intent of the Legislature that no further appropriation shall be made, other than that provided by Section 75.65, and no reimbursement is required by this chapter pursuant to Section 6 of Article XIIIB of the California Constitution or Section 2231, because the county has authority pursuant to Section 75.60 to allocate additional revenues generated pursuant to this chapter to pay for administrative costs mandated by this chapter."]
  -- CA:75.70@RTC75.70.20142888
  | .schoolShares =>
    ["(a) Notwithstanding any other law, for the 1983–84 fiscal year, each county auditor shall allocate to all elementary, high school, and unified school districts within the county in proportion to each school district’s average daily attendance, as certified by the Superintendent of Public Instruction for purposes of the advance apportionment of state aid in the then current fiscal year, without respect to the allocation of property tax revenues pursuant to Chapter 6 (commencing with Section 95) of Part 0.5, and without respect to allocation and payment of funds as provided for in subdivision (b) of Section 33670 of the Health and Safety Code, an amount equal to the additional revenues generated by the rate levied pursuant to subdivision (a) of Section 1 of Article XIIIA of the California Constitution applied to the increased assessments for the current roll under this chapter. Additional revenues generated by a rate or rates levied in excess of the limitation prescribed by subdivision (a) of Section 1 of Article XIIIA of the California Constitution shall be allocated to the fund for which the tax rate or rates were levied.",
     "(b) For the 1984–85 fiscal year, the county auditor shall, without respect to the allocation of property tax revenues pursuant to Chapter 6 (commencing with Section 95) of Part 0.5, do all of the following:",
     "(1) Make the allocation and payment of funds as provided in Section 33670 of the Health and Safety Code.",
     "(2) Allocate to the county the amount determined pursuant to Section 75.60.",
     "(3) Allocate to the county an amount equal to the total amount of additional revenues generated by the rate levied pursuant to subdivision (a) of Section 1 of Article XIIIA of the California Constitution applied to the increased assessments under this chapter, less the amount determined pursuant to paragraphs (1) and (2), the remainder multiplied by the county’s property tax apportionment factor determined pursuant to Section 97.5.",
     "(4) Allocate to each community college district and county superintendent of schools within the county an amount equal to the total amount of additional revenues generated by the rate levied pursuant to subdivision (a) of Section 1 of Article XIIIA of the California Constitution applied to the increased assessments under this chapter, less the amount determined pursuant to paragraphs (1) and (2), the remainder multiplied by each county superintendent of schools’ and community college district’s property tax apportionment factor determined pursuant to Section 97.5.",
     "(5) Allocate to each city within the county an amount equal to the total amount of additional revenue generated by the rate levied pursuant to subdivision (a) of Section 1 of Article XIIIA of the California Constitution applied to the increased assessments under this chapter, less the amount determined pursuant to paragraphs (1) and (2), the remainder multiplied by each city’s property tax apportionment factor determined pursuant to Section 97.5.",
     "(6) Allocate to each special district within the county an amount equal to the total amount of additional revenues generated by the rate levied pursuant to subdivision (a) of Section 1 of Article XIIIA of the California Constitution applied to the increased assessments under this chapter, less the amount determined pursuant to paragraphs (1) and (2), the remainder multiplied by each special district’s property tax apportionment factor determined pursuant to Section 97.5. The amount allocated to each special district which is governed by the board of supervisors of a county or whose governing board is the same as the board of supervisors of a county, shall be subject to Section 98.6.",
     "(7) Allocate the remaining revenues generated by the rate levied pursuant to subdivision (a) of Section 1 of Article XIIIA of the California Constitution applied to the increased assessments under this chapter to all elementary, high school, and unified school districts within the county in proportion to each school district’s average daily attendance, as certified by the Superintendent of Public Instruction for purposes of the advance apportionment of state aid in the then current fiscal year.",
     "(8) Allocate additional revenues generated by a rate levied in excess of the limitation prescribed by subdivision (a) of Section 1 of Article XIIIA of the California Constitution to the fund or funds for which the tax rate or rates were levied.",
     "These allocations shall be made on a timely basis but no later than 30 calendar days after the close of the preceding monthly or four-weekly accounting period.",
     "(c) For the 1985–86 fiscal year, and each fiscal year thereafter, the county auditor shall, without respect to the allocation of property tax revenues pursuant to Chapter 6 (commencing with Section 95) of Part 0.5, do all of the following:",
     "(1) Make the allocation and payment of funds as provided in Section 33670 of the Health and Safety Code.",
     "(2) Allocate and pay to the county an amount equal to the total amount of additional revenues generated by the rate levied pursuant to subdivision (a) of Section 1 of Article XIIIA of the California Constitution applied to the increased assessments under this chapter, less the amount determined pursuant to paragraph (1), the remainder multiplied by the county’s property tax apportionment factor determined pursuant to Section 96.2.",
     "(3) Allocate and pay to each county superintendent of schools and community college district within the county an amount equal to the total amount of additional revenues generated by the rate levied pursuant to subdivision (a) of Section 1 of Article XIIIA of the California Constitution applied to the increased assessments under this chapter, less the amount determined pursuant to paragraph (1), the remainder multiplied by each county superintendent of schools’ and community college district’s property tax apportionment factor determined pursuant to Section 96.2.",
     "(4) Allocate and pay to each city within the county an amount equal to the total amount of additional revenues generated by the rate levied pursuant to subdivision (a) of Section 1 of Article XIIIA of the California Constitution applied to the increased assessments under this chapter, less the amount determined pursuant to paragraph (1), the remainder multiplied by each city’s property tax apportionment factor determined pursuant to Section 96.2.",
     "(5) Allocate and pay to each special district within the county an amount equal to the total amount of additional revenues generated by the rate levied pursuant to subdivision (a) of Section 1 of Article XIIIA of the California Constitution applied to the increased assessments under this chapter, less the amount determined pursuant to paragraph (1), the remainder multiplied by each special district’s property tax apportionment factor determined pursuant to Section 96.2. The amount allocated to each special district which is governed by the board of supervisors of a county or whose governing body is the same as the board of supervisors of a county, shall be subject to Section 98.6.",
     "(6) Allocate and pay the remaining revenues generated by the rate levied pursuant to subdivision (a) of Section 1 of Article XIIIA of the California Constitution applied to the increased assessments under this chapter to all elementary, high school, and unified school districts within the county in proportion to each school district’s average daily attendance, as certified by the Superintendent of Public Instruction for the purposes of the advance apportionment of state aid in the then current fiscal year.",
     "(7) Allocate and pay additional revenues generated by a rate levied in excess of the limitation prescribed by subdivision (a) of Section 1 of Article XIIIA of the California Constitution to the fund or funds for which the tax rate or rates were levied.",
     "These allocations and payments shall be made on a timely basis but no later than 30 calendar days after the close of the preceding monthly or four-weekly accounting period. For a county with a population of 500,000 or less, the allocations may be made on a biannual basis.",
     "(d) For purposes of the certification made by the Superintendent of Public Instruction pursuant to paragraph (6) of subdivision (c), the average daily attendance of the following school districts shall be deemed to be zero:",
     "(1) In the case of multicounty school districts, the portions of the school districts located other than in the county of control.",
     "(2) A school district that is an excess tax school entity, as defined in subdivision (n) of Section 95, in the prior fiscal year.",
     "(e) The Superintendent of Public Instruction shall certify the appropriate counts of average daily attendance pursuant to subdivision (a) to each county auditor no later than July 15 of each applicable fiscal year.",
     "(f) If the average daily attendance of all elementary, high school, and unified school districts within the county is deemed to be zero by the Superintendent of Public Instruction pursuant to subdivision (d), the county auditor shall reallocate the revenues described in paragraph (6) of subdivision (c) to the entities listed in paragraphs (2) to (5), inclusive, of subdivision (c), in proportion to each entity’s percentage of revenues in comparison to the aggregate total of revenues.",
     "(g) On or before November 15 and April 15, the auditor of each county shall furnish to the Superintendent of Public Instruction the estimated amount of tax receipts pursuant to this section of each school district situated within his or her county.",
     "(h) In the event property tax revenues under this chapter are generated by a change in ownership or completed new construction which occurred on or before May 31, 1984, but are collected subsequent to the 1983–84 fiscal year, the revenues for the current roll shall be allocated to school districts as if they had been collected and allocated during this 1983–84 fiscal year. Any of the aforementioned revenues which are collected in the 1984–85 fiscal year shall be applied to school apportionments for the 1984–85 fiscal year."]
  -- CA:75.71@RTC75.71.19844482
  | .directDistrict =>
    ["Notwithstanding any other provision of law, the amounts allocated pursuant to this chapter to a special district, other than a special district governed by a county board of supervisors or whose governing board is the same as the county board of supervisors, shall not be reduced pursuant to Section 98.6 and shall be disbursed directly to the district by the county auditor."]
  -- CA:75.72@RTC75.72.1985106118
  | .lateProceeds =>
    ["Any penalties, costs, or other charges resulting from delinquency of supplemental taxes shall be distributed pursuant to Part 8 (commencing with Section 4651)."]
  -- CA:75.80@RTC75.80.1983110217.5
  | .commencement =>
    ["This chapter shall apply to changes in ownership occurring, and new construction completed, on or after July 1, 1983."]
  -- CA:80@RTC80.19875373
  | .originalOrLater =>
    ["(a) An application for reduction in the base-year value of an assessment on the current local roll may be filed during the regular filing period for that year as set forth in Section 1603 or Section 1840, subject to the following limitations:",
     "(1) The base-year value determined by a local board of equalization or by the State Board of Equalization, originally or on remand by a court, or by a court shall be conclusively presumed to be the base-year value for any 1975 assessment which was appealed.",
     "(2) The base-year value determined pursuant to paragraph (1) of subdivision (a) of Section 110.1 shall be conclusively presumed to be the base-year value unless an equalization application is filed no later than the regular filing period following the 1980 lien date. Once an application is filed, the base-year value determined pursuant to that application shall be conclusively presumed to be the base-year value for that assessment.",
     "(3) The base-year value determined pursuant to paragraph (2) of subdivision (a) of Section 110.1 shall be conclusively presumed to be the base-year value, unless an application for equalization is filed during the regular equalization period for the year in which the assessment is placed on the assessment roll or in any of the three succeeding years. Once an application is filed, the base-year value determined pursuant to that application shall be conclusively presumed to be the base-year value for that assessment.",
     "(4) The base-year value determined pursuant to Section 51.5 shall be conclusively presumed to be the base-year value unless an application for equalization is filed during the appropriate equalization period for the year in which the error is corrected or in any of the three succeeding years. Once an application is filed, the base-year value determined pursuant to that application shall be conclusively presumed to be the base-year value for that assessment.",
     "(5) Any reduction in assessment made as the result of an appeal under this section shall apply for the assessment year in which the appeal is taken and prospectively thereafter.",
     "(b) This section does not prohibit the filing of an application for appeal where a new value was placed on the roll pursuant to Section 51.",
     "(c) An application for equalization made pursuant to Section 620 or Section 1605 when determined, shall be conclusively presumed to be the base-year value in the same manner as provided herein."]
  -- CA:81@RTC81.1979242
  | .modernBase =>
    ["Where real property has been assessed using a base value other than the 1975 base value, the applicant in equalization proceedings pursuant to Chapter 1 (commencing with Section 1601) of Part 3 may establish the correct base year value applicable to the current year’s assessment, subject to the limitations of Section 80."]
  -- CA:82@RTC82.2017803
  | .unfinishedAppeal =>
    ["An application for reduction in the value of new construction that is in progress on the lien date on the current roll may be filed during the regular filing period for that year as set forth in Section 1603 or 1840. An application for reduction in the base year value determined upon completion of new construction may be filed during the regular equalization period for the year in which the assessment is placed on the assessment roll or in any of the three succeeding years, as provided in Section 80."]
  -- CA:90@RTC90.1979242
  | .newOwnerMustReport =>
    ["Assessees shall report change in ownership information to the assessor as provided in Article 2.5 (commencing with Section 480) of Chapter 3 of Part 2."]
  -- CA:175@RTC175.19888305
  | .deemedValid =>
    ["All deeds heretofore and hereafter issued to any taxing agency, including taxing agencies which have their own system for the levying and collection of taxes, by reason of the delinquency of property taxes or assessments levied by any taxing agency or revenue district, shall be conclusively presumed to be valid unless held to be invalid in an appropriate proceeding in a court of competent jurisdiction to determine the validity of the deed commenced within one year after the execution of the deed, or within one year after the effective date of this section, whichever is later. These proceedings may be prosecuted within the time limits specified above in the manner and subject to the provisions of Sections 3618 to 3636, inclusive."]
  -- CA:177@RTC177.19531655
  | .fiveYearsFromSale =>
    ["(a) A proceeding based on an alleged invalidity or irregularity of any deed heretofore or hereafter issued upon the sale of property by any taxing agency, including taxing agencies which have their own system for the levying and collection of taxes, in the enforcement of delinquent property taxes or assessments, or a proceeding based on an alleged invalidity or irregularity of any proceedings leading up to such deed, can only be commenced within one year after the date of recording of such deed in the county recorder’s office or within one year after June 1, 1954, whichever is later.",
     "(b) A defense based on an alleged invalidity or irregularity of any deed heretofore or hereafter issued upon the sale of property by any taxing agency, including taxing agencies which have their own system for the levying and collection of taxes, in the enforcement of delinquent property taxes or assessments, or a defense based on an alleged invalidity or irregularity of any proceedings leading up to such deed, can only be maintained in a proceeding commenced within one year after the date of recording of such deed in the county recorder’s office or within one year after June 1, 1954, whichever is later.",
     "(c) Sections 351 to 358, inclusive, of the Code of Civil Procedure do not apply to the time within which a proceeding may be brought under the provisions of this section.",
     "(d) Nothing in this section shall operate to extend the time within which any proceeding based on the alleged invalidity or irregularity of any tax deed may be brought under any other section of this code.",
     "(e) This section shall not apply to any deed issued by a taxing agency within five years from the time the property was sold to said taxing agency."]
  -- US:1445
  | .foreignClosing =>
    ["Except as otherwise provided in this section, in the case of any disposition of a United States real property interest (as defined in section 897(c)) by a foreign person, the transferee shall be required to deduct and withhold a tax equal to 15 percent of the amount realized on the disposition.",
     "No person shall be required to deduct and withhold any amount under subsection (a) with respect to a disposition if paragraph (2), (3), (4), (5), or (6) applies to the transaction.",
     "Except as provided in paragraph (7), this paragraph applies to the disposition if the transferor furnishes to the transferee an affidavit by the transferor stating, under penalty of perjury, the transferor’s United States taxpayer identification number and that the transferor is not a foreign person.",
     "Except as provided in paragraph (7), this paragraph applies in the case of a disposition of any interest in any domestic corporation if the domestic corporation furnishes to the transferee an affidavit by the domestic corporation stating, under penalty of perjury, that—",
     "the domestic corporation is not and has not been a United States real property holding corporation (as defined in section 897(c)(2)) during the applicable period specified in section 897(c)(1)(A)(ii), or",
     "as of the date of the disposition, interests in such corporation are not United States real property interests by reason of section 897(c)(1)(B).",
     "This paragraph applies to the disposition if the transferee receives a qualifying statement at such time, in such manner, and subject to such terms and conditions as the Secretary may by regulations prescribe.",
     "For purposes of subparagraph (A), the term “qualifying statement” means a statement by the Secretary that—",
     "the transferor either—",
     "has reached agreement with the Secretary (or such agreement has been reached by the transferee) for the payment of any tax imposed by section 871(b)(1) or 882(a)(1) on any gain recognized by the transferor on the disposition of the United States real property interest, or",
     "is exempt from any tax imposed by section 871(b)(1) or 882(a)(1) on any gain recognized by the transferor on the disposition of the United States real property interest, and",
     "the transferor or transferee has satisfied any transferor’s unsatisfied withholding liability or has provided adequate security to cover such liability.",
     "This paragraph applies to the disposition if—",
     "the property is acquired by the transferee for use by him as a residence, and",
     "the amount realized for the property does not exceed $300,000.",
     "This paragraph applies if the disposition is of a share of a class of stock that is regularly traded on an established securities market.",
     "Paragraph (2), (3), or (9) (as the case may be) shall not apply to any disposition—",
     "if—",
     "the transferee or qualified substitute has actual knowledge that the affidavit referred to in such paragraph, or the statement referred to in paragraph (9)(A)(ii), is false, or",
     "the transferee or qualified substitute receives a notice (as described in subsection (d)) from a transferor’s agent, transferee’s agent, or qualified substitute that such affidavit or statement is false, or",
     "if the Secretary by regulations requires the transferee or qualified substitute to furnish a copy of such affidavit or statement to the Secretary and the transferee or qualified substitute fails to furnish a copy of such affidavit or statement to the Secretary at such time and in such manner as required by such regulations.",
     "No person shall be required to deduct and withhold any amount under subsection (a) with respect to a disposition which is treated as a disposition of a United States real property interest solely by reason of section 897(h)(5).",
     "For purposes of paragraphs (2) and (7)—",
     "Paragraph (2) shall be treated as applying to a transaction if, in connection with a disposition of a United States real property interest—",
     "the affidavit specified in paragraph (2) is furnished to a qualified substitute, and",
     "the qualified substitute furnishes a statement to the transferee stating, under penalty of perjury, that the qualified substitute has such affidavit in his possession.",
     "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out this paragraph.",
     "The amount required to be withheld under this section with respect to any disposition shall not exceed the amount (if any) determined under subparagraph (B) as the transferor’s maximum tax liability.",
     "At the request of the transferor or transferee, the Secretary shall determine, with respect to any disposition, the transferor’s maximum tax liability.",
     "Subject to such terms and conditions as the Secretary may by regulations prescribe, a transferor may seek and obtain a refund of any amounts withheld under this section in excess of the transferor’s maximum tax liability.",
     "At the request of the transferor or transferee, the Secretary may prescribe a reduced amount to be withheld under this section if the Secretary determines that to substitute such reduced amount will not jeopardize the collection of the tax imposed by section 871(b)(1) or 882(a)(1).",
     "Requests for—",
     "qualifying statements under subsection (b)(4),",
     "determinations of transferor’s maximum tax liability under paragraph (1), and",
     "reductions under paragraph (2) in the amount required to be withheld,",
     "shall be made at the time and manner, and shall include such information, as the Secretary shall prescribe by regulations.",
     "The Secretary shall take action with respect to any request described in subparagraph (A) within 90 days after the Secretary receives the request.",
     "In the case of a disposition—",
     "of property which is acquired by the transferee for use by the transferee as a residence,",
     "with respect to which the amount realized for such property does not exceed $1,000,000, and",
     "to which subsection (b)(5) does not apply,",
     "subsection (a) shall be applied by substituting “10 percent” for “15 percent”.",
     "If—",
     "the transferor furnishes the transferee or qualified substitute an affidavit described in paragraph (2) of subsection (b) or a domestic corporation furnishes the transferee an affidavit described in paragraph (3) of subsection (b), and",
     "in the case of—",
     "any transferor’s agent—",
     "such agent has actual knowledge that such affidavit is false, or",
     "in the case of an affidavit described in subsection (b)(2) furnished by a corporation, such corporation is a foreign corporation, or",
     "any transferee’s agent or qualified substitute, such agent or substitute has actual knowledge that such affidavit is false,",
     "such agent or qualified substitute shall so notify the transferee at such time and in such manner as the Secretary shall require by regulations.",
     "If any transferor’s agent, transferee’s agent, or qualified substitute is required by paragraph (1) to furnish notice, but fails to furnish such notice at such time or times and in such manner as may be required by regulations, such agent or substitute shall have the same duty to deduct and withhold that the transferee would have had if such agent or substitute had complied with paragraph (1).",
     "An agent’s or substitute’s liability under subparagraph (A) shall be limited to the amount of compensation the agent or substitute derives from the transaction.",
     "For purposes of this subsection, the term “transferor’s agent” means any person who represents the transferor—",
     "in any negotiation with the transferee or any transferee’s agent related to the transaction, or",
     "in settling the transaction.",
     "For purposes of this subsection, the term “transferee’s agent” means any person who represents the transferee—",
     "in any negotiation with the transferor or any transferor’s agent related to the transaction, or",
     "in settling the transaction.",
     "For purposes of this subsection, a person shall not be treated as a transferor’s agent or transferee’s agent with respect to any transaction merely because such person performs 1 or more of the following acts:",
     "The receipt and the disbursement of any portion of the consideration for the transaction.",
     "The recording of any document in connection with the transaction.",
     "In the case of any disposition of a United States real property interest as defined in section 897(c) (other than a disposition described in paragraph (4) or (5)) by a domestic partnership, domestic trust, or domestic estate, such partnership, the trustee of such trust, or the executor of such estate (as the case may be) shall be required to deduct and withhold under subsection (a) a tax equal to the highest rate of tax in effect for the taxable year under section 11(b) (or, to the extent provided in regulations, 20 percent) multiplied by the gain realized to the extent such gain—",
     "is allocable to a foreign person who is a partner or beneficiary of such partnership, trust, or estate, or",
     "is allocable to a portion of the trust treated as owned by a foreign person under subpart E of part I of subchapter J.",
     "In the case of any distribution by a foreign corporation on which gain is recognized under subsection (d) or (e) of section 897, the foreign corporation shall deduct and withhold under subsection (a) a tax equal to the highest rate of tax in effect for the taxable year under section 11(b) multiplied by the amount of gain recognized on such distribution under such subsection.",
     "If a domestic corporation which is or has been a United States real property holding corporation (as defined in section 897(c)(2)) during the applicable period specified in section 897(c)(1)(A)(ii) distributes property to a foreign person in a transaction to which section 302 or part II of subchapter C applies, such corporation shall deduct and withhold under subsection (a) a tax equal to 15 percent of the amount realized by the foreign shareholder. The preceding sentence shall not apply if, as of the date of the distribution, interests in such corporation are not United States real property interests by reason of section 897(c)(1)(B). Rules similar to the rules of the preceding provisions of this paragraph shall apply in the case of any distribution to which section 301 applies and which is not made out of the earnings and profits of such a domestic corporation.",
     "A domestic or foreign partnership, the trustee of a domestic or foreign trust, or the executor of a domestic or foreign estate shall be required to deduct and withhold under subsection (a) a tax equal to 15 percent of the fair market value (as of the time of the taxable distribution) of any United States real property interest distributed to a partner of the partnership or a beneficiary of the trust or estate, as the case may be, who is a foreign person in a transaction which would constitute a taxable distribution under the regulations promulgated by the Secretary pursuant to section 897.",
     "To the extent provided in regulations, the transferee of a partnership interest or of a beneficial interest in a trust or estate shall be required to deduct and withhold under subsection (a) a tax equal to 15 percent of the amount realized on the disposition.",
     "If any portion of a distribution from a qualified investment entity (as defined in section 897(h)(4)) to a nonresident alien individual or a foreign corporation is treated under section 897(h)(1) as gain realized by such individual or corporation from the sale or exchange of a United States real property interest, the qualified investment entity shall deduct and withhold under subsection (a) a tax equal to the highest rate of tax in effect for the taxable year under section 11(b) (or, to the extent provided in regulations, 20 percent) multiplied by the amount so treated.",
     "The Secretary shall prescribe such regulations as may be necessary to carry out the purposes of this subsection, including regulations providing for exceptions from provisions of this subsection and regulations for the application of this subsection in the case of payments through 1 or more entities.",
     "For purposes of this section—",
     "The term “transferor” means the person disposing of the United States real property interest.",
     "The term “transferee” means the person acquiring the United States real property interest.",
     "The term “foreign person” means any person other than—",
     "a United States person, and",
     "except as otherwise provided by the Secretary, an entity with respect to which section 897 does not apply by reason of subsection (l) thereof.",
     "The term “transferor’s maximum tax liability” means, with respect to the disposition of any interest, the sum of—",
     "the maximum amount which the Secretary determines could be imposed as tax under section 871(b)(1) or 882(a)(1) by reason of the disposition, plus",
     "the amount the Secretary determines to be the transferor’s unsatisfied withholding liability with respect to such interest.",
     "The term “transferor’s unsatisfied withholding liability” means the withholding obligation imposed by this section on the transferor’s acquisition of the United States real property interest or on the acquisition of a predecessor interest, to the extent such obligation has not been satisfied.",
     "The term “qualified substitute” means, with respect to a disposition of a United States real property interest—",
     "the person (including any attorney or title company) responsible for closing the transaction, other than the transferor’s agent, and",
     "the transferee’s agent."]
  -- CA:18662@RTC18662.2021661
  | .closingChoice =>
    ["(a) The Franchise Tax Board may, by regulation, require any person, in whatever capacity acting, including lessees or mortgagors of real or personal property, fiduciaries, employers, and any officer or department of the state, or any political subdivision or agency of the state, or any city organized under a freeholder’s charter, or any political body not a subdivision or agency of the state, having the control, receipt, custody, disposal, or payment of items of income specified in subdivision (b), to withhold an amount, determined by the Franchise Tax Board to reasonably represent the amount of tax due when the items of income are included with other income of the taxpayer, and to transmit the amount withheld to the Franchise Tax Board at the time as it may designate.",
     "(b) The items of income referred to in subdivision (a) are interest, dividends, rents, prizes and winnings, premiums, annuities, emoluments, compensation for services, including bonuses, partnership income or gains, and other fixed or determinable annual or periodical gains, profits, and income.",
     "(c) The Franchise Tax Board may authorize the tax under subdivision (a) to be deducted and withheld from the interest upon any securities the owners of which are not known to the withholding agent.",
     "(d) Any person that fails to withhold from any payments any amounts required to be withheld by this section or fails to remit the taxes withheld is liable for the amount specified in Section 18668.",
     "(e) (1) This subdivision applies to any disposition of a California real property interest by:",
     "(A) Any person, other than either of the following:",
     "(i) Except as otherwise provided in this subdivision, a corporation, including an entity classified for tax purposes as a corporation under Part 11 (commencing with Section 23001).",
     "(ii) Except as otherwise provided in this subdivision, a partnership, as determined in accordance with Subchapter K of Chapter 1 of Subtitle A of the Internal Revenue Code, including an entity classified as a partnership for tax purposes under Part 10 (commencing with Section 17001).",
     "(B) A corporation or partnership, if that corporation or partnership immediately after the transfer of the title to the California real property has no permanent place of business in California. For purposes of this subdivision, a corporation or partnership has no permanent place of business in California if all of the following apply:",
     "(i) It is not organized and existing under the laws of California.",
     "(ii) It does not qualify with the office of the Secretary of State to transact business in California.",
     "(iii) It does not maintain and staff a permanent office in California.",
     "(2) (A) Except as provided in subparagraph (B), in the case of any disposition of a California real property interest by a transferor described in paragraph (1), the transferee, including for this purpose any intermediary or accommodator in a deferred exchange, is required to withhold an amount equal to 31/3 percent of the sales price of the California real property conveyed.",
     "(B) If the transferor makes an election under this subparagraph, the transferee, including any intermediary or accommodator in a deferred exchange, is required to withhold an amount equal to an amount certified by the transferor in writing under penalty of perjury. The amount certified shall not be less than the gain required to be recognized under Part 10 (commencing with Section 17001) and Part 11 (commencing with Section 23001) on the disposition of the California real property multiplied by the rate specified in either Section 23151 or Section 23186, as applicable, for transferors that are corporations, or the highest rate specified in Section 17041 for transferors other than corporations. For purposes of applying the previous sentence, the following shall apply:",
     "(i) The highest rate specified in Section 17041 is determined without regard to any other tax rate specified under Part 10 (commencing with Section 17001) irrespective of whether the applicable statute provides that tax shall be treated as if imposed under Section 17041.",
     "(ii) For corporations that are “S” corporations subject to the modified tax rate specified in Section 23802, the rate shall be the sum of the rate specified in subdivision (b) of Section 23802 and the highest rate specified in Section 17041, as described in clause (i).",
     "(C) (i) The written certification required by subparagraph (B) shall be in a form, as prescribed by the Franchise Tax Board. The form shall provide as follows:",
     "“Title and escrow persons and exchange accommodators are not authorized to provide legal or accounting advice for purposes of determining withholding amounts. Transferors are strongly encouraged to consult with a competent tax professional for this purpose.”",
     "(ii) The Franchise Tax Board shall make this form available electronically on its Web site in a format that allows a transferor to complete and print the form. The Franchise Tax Board shall also provide electronic means to enable the transferor to estimate the amount of gain required to be recognized by the transferor in the transaction. Any form or worksheet, electronic or otherwise, developed for this purpose shall provide as follows:",
     "“Title and escrow persons and exchange accommodators are not authorized to provide legal or accounting advice for purposes of determining withholding amounts. Transferors are strongly encouraged to consult with a competent tax professional for this purpose.”",
     "(3) Notwithstanding any other provision of this subdivision, all of the following shall apply:",
     "(A) No transferee is required to withhold any amount under this subdivision unless the sales price of the California real property conveyed exceeds one hundred thousand dollars ($100,000).",
     "(B) No transferee, other than an intermediary or an accommodator in a deferred exchange, is required to withhold any amount under this subdivision unless written notification of the withholding requirements of this subdivision has been provided by the real estate escrow person.",
     "(C) (i) No transferee, trustee under a deed of trust, or mortgagee under a mortgage with a power of sale is required to withhold under this subdivision when the transferee has acquired California real property at a sale pursuant to a power of sale under a mortgage or deed of trust or a sale pursuant to a decree of foreclosure or has acquired the property by a deed in lieu of foreclosure.",
     "(ii) No transferee is required to withhold under this subdivision when the transferor is a bank acting as trustee other than a trustee of a deed of trust.",
     "(D) No transferee, including for this purpose any intermediary or accommodator in a deferred exchange, is required to withhold any amount under this subdivision if the transferee, in good faith and based on all the information of which the transferee has knowledge, relies on a written certificate executed by the transferor, certifying, under penalty of perjury, one of the following:",
     "(i) (I) The California real property being conveyed is the seller’s or decedent’s principal residence, within the meaning of Section 121 of the Internal Revenue Code.",
     "(II) The last use of the property being conveyed was use by the transferor as the transferor’s principal residence within the meaning of Section 121 of the Internal Revenue Code.",
     "(ii) (I) The California real property being conveyed is being exchanged, or will be exchanged, for property of like kind, within the meaning of Section 1031 of the Internal Revenue Code, but only to the extent of the amount of the gain not required to be recognized for California income or franchise tax purposes under Section 1031 of the Internal Revenue Code.",
     "(II) Subclause (I) may not apply if an exchange does not qualify for nonrecognition treatment for California income or franchise tax purposes under Section 1031 of the Internal Revenue Code, in whole or in part, due to the failure of the transaction to comply with the provisions of Section 1031(a)(3) of the Internal Revenue Code, relating to the requirement that property be identified and that the exchange be completed not more than 180 days after the transfer of the exchanged property.",
     "(III) In any case where clause (ii) applies, the transferee, including for this purpose any intermediary or accommodator in a deferred exchange, is required to notify the Franchise Tax Board in writing within 10 days of the expiration of the statutory periods specified in Section 1031(a)(3) of the Internal Revenue Code and thereafter remit the applicable withholding amounts determined under this subdivision in accordance with paragraph (4), but only to the extent that an intermediary or accommodator has received amounts from the disposition of California real property and has not disbursed those amounts for the purpose of completing an exchange or exchanges within the meaning of Section 1031 of the Internal Revenue Code, relating to exchange of real property held for productive use or investment.",
     "(IV) (ia) The Franchise Tax Board may prescribe any regulations necessary or appropriate to carry out the purposes of subclause (III), including, but not limited to, any regulations to clarify the meaning of disbursement for the purpose of completing an exchange or exchanges within the meaning of Section 1031 of the Internal Revenue Code.",
     "(ib) The Franchise Tax Board may prescribe rules, guidelines, procedures, or other guidance to carry out the purposes of subclause (III). Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any rule, guideline, procedure, or other guidance prescribed by the Franchise Tax Board pursuant to subclause (III).",
     "(iii) The California real property has been compulsorily or involuntarily converted, within the meaning of Section 1033 of the Internal Revenue Code, and the transferor intends to acquire property similar or related in service or use so as to be eligible for nonrecognition of gain for California income tax purposes under Section 1033 of the Internal Revenue Code.",
     "(iv) The transaction will result in either a net loss or a net gain not required to be recognized for California income or franchise tax purposes.",
     "(v) The transferor is a corporation with a permanent place of business in California.",
     "(E) (i) In the case of any transaction otherwise subject to this subdivision that qualifies as an “installment sale,” within the meaning of Section 453(b) of the Internal Revenue Code, for California income tax purposes, the provisions of this subdivision shall be separately applied to each principal payment to be made under the terms of the installment sale agreement between the parties.",
     "(ii) For purposes of clause (i), subparagraph (A) of paragraph (3) does not apply to each individual payment to be received under the terms of the installment sale agreement.",
     "(4) (A) Amounts withheld and payments made in accordance with this subdivision shall be reported and remitted to the Franchise Tax Board in the form and manner and at the time specified by the Franchise Tax Board. Notwithstanding the foregoing, funds withheld on individual transactions by real estate escrow persons may, at the option of the real estate escrow person, be remitted by the 20th day of the month following the close of escrow for the individual transaction, or may be remitted on a monthly basis in combination with other transactions closed during that month.",
     "(B) The transferor shall submit a copy of the written certificate and supporting documentation for the reduced withholding specified in subparagraph (B) of paragraph (2) or subparagraph (D) of paragraph (3), executed by the transferor, to the Franchise Tax Board upon request.",
     "(5) For purposes of this subdivision, “California real property interest” means an interest in real property located in California and defined in Section 897(c)(1)(A)(i) of the Internal Revenue Code.",
     "(6) For purposes of this subdivision, “real estate escrow person” means any of the following persons involved in the real estate transaction:",
     "(A) The person, including any attorney, escrow company, or title company, responsible for closing the transaction.",
     "(B) If no person described in subparagraph (A) is responsible for closing the transaction, then any other person who receives and disburses the consideration or value for the interest or property conveyed.",
     "(7) (A) Unless the real estate escrow person provides “assistance,” it shall be unlawful for any real estate escrow person to charge any customer for complying with the requirements of this subdivision.",
     "(B) For purposes of this paragraph, “assistance” includes, but is not limited to, helping the parties clarify with the Franchise Tax Board the issue of whether withholding is required under this subdivision or, upon request of the parties, withholding an amount under this subdivision and remitting that amount to the Franchise Tax Board.",
     "(C) For purposes of this paragraph, “assistance” does not include providing the written notification of the withholding requirements of this subdivision.",
     "(D) In a case where the real estate escrow person provides “assistance” in complying with the withholding requirements of this subdivision, it shall be unlawful for the real estate escrow person to charge any customer a fee that exceeds forty-five dollars ($45).",
     "(8) For purposes of this subdivision, “sales price” means the sum of all of the following:",
     "(A) The cash paid, or to be paid, but excluding for this purpose any stated or unstated interest or original issue discount, as determined under Sections 1271 through 1275, inclusive, of the Internal Revenue Code.",
     "(B) The fair market value of other property transferred, or to be transferred.",
     "(C) The outstanding amount of any liability assumed by the transferee or to which the California real property interest is subject immediately before and after the transfer.",
     "(9) The Franchise Tax Board may prescribe, by forms, instructions, published notices, or regulations, any requirements necessary for the efficient administration of this subdivision relating to the treatment of “de minimis” amounts otherwise required under this section.",
     "(f) Withholding is not required under this section with respect to wages, salaries, fees, or other compensation paid by a corporation for services performed in California for that corporation to a nonresident corporate director for director services, including attendance at a board of directors’ meeting.",
     "(g) In the case of any payment described in subdivision (f), the person making the payment shall do each of the following:",
     "(1) File a return with the Franchise Tax Board at the time and in the form and manner specified by the Franchise Tax Board.",
     "(2) Provide the payee with a statement at the time and in the form and manner specified by the Franchise Tax Board.",
     "(h) (1) The amendments to this section made by Chapter 488 of the Statutes of 2002 apply to dispositions of California real property interests that occur on or after January 1, 2003.",
     "(2) In the case of any payments received on or after January 1, 2003, pursuant to an installment sale agreement relating to a disposition occurring before January 1, 2003, the amendments to this section made by Chapter 488 of the Statutes of 2002 do not apply to those payments.",
     "(i) (1) The amendments made to this section by the act adding this subdivision shall apply to dispositions of California real property interests that occur on or after January 1, 2009.",
     "(2) In the case of any payments received on or after January 1, 2009, pursuant to an installment sale agreement relating to a disposition occurring before January 1, 2009, the amendments made to this section by the act adding this subdivision do not apply to those payments.",
     "(j) The amendments made to this section by the act adding this subdivision shall apply to dispositions of California real property interests that occur on or after January 1, 2022."]
  -- CA:18668@RTC18668.20083054
  | .unnotified =>
    ["(a) Every person required under this article to deduct and withhold any tax is hereby made liable for that tax, to the extent provided by this section. Any amount required to be deducted and paid to the Franchise Tax Board under this article shall be considered the tax of that person. Unless it is shown that the failure is due to reasonable cause, any person who fails to withhold from any payments any amount required to be withheld under this article or who fails to transmit the withheld amounts to the Franchise Tax Board on or before the due date required by regulations is liable for the amount actually withheld, or the amount of taxes due from the taxpayer to whom the payments are made, whichever is greater, but not in excess of the amount required to be withheld.",
     "(b) If any amount required to be withheld under this article is not paid to the Franchise Tax Board on or before the due date required by regulations, interest shall be assessed at the adjusted annual rate established pursuant to Section 19521, computed from the due date to the date paid.",
     "(c) Whenever any person has withheld any amount pursuant to this article, the amount so withheld shall be held to be a special fund in trust for the State of California.",
     "(d) In lieu of the amount provided for in subdivision (a), unless it is shown that the failure to withhold is due to reasonable cause, whenever any transferee is required to withhold any amount pursuant to subdivision (e) of Section 18662, the transferee is liable for the greater of the following amounts for failure to withhold only after the transferee, as specified, is notified in writing of the requirements under subdivision (e) of Section 18662:",
     "(1) Five hundred dollars ($500).",
     "(2) Ten percent of the amount required to be withheld under subdivision (e) of Section 18662.",
     "(e) (1) Unless it is shown that the failure to notify is due to reasonable cause, the real estate escrow person is liable for the amount specified in subdivision (d), when written notification of the withholding requirements of subdivision (e) of Section 18662 is not provided to the transferee, other than a transferee that is an intermediary or accommodator in a deferred exchange, and the California real property disposition is subject to withholding under subdivision (e) of Section 18662.",
     "(2) The real estate escrow person shall provide written notification to the transferee (other than a transferee that is an intermediary or accommodator in a deferred exchange) in substantially the same form as follows:",
     "“In accordance with Section 18662 of the Revenue and Taxation Code, a buyer may be required to withhold an amount equal to 31/3 percent of the sales price or the amount that is specified in a written certificate executed by the transferor in the case of a disposition of California real property interest by either:",
     "1. A seller who is an individual, trust, or estate or when the disbursement instructions authorize the proceeds to be sent to a financial intermediary of the seller, OR",
     "2. A corporate or partnership seller that has no permanent place of business in California immediately after the transfer of title to the California real property.",
     "The buyer may become subject to penalty for failure to withhold an amount equal to the greater of 10 percent of the amount required to be withheld or five hundred dollars ($500).",
     "However, notwithstanding any other provision included in the California statutes referenced above, no buyer will be required to withhold any amount or be subject to penalty for failure to withhold if:",
     "1. The sales price of the California real property conveyed does not exceed one hundred thousand dollars ($100,000), OR",
     "2. The seller executes a written certificate, under the penalty of perjury, certifying that the seller is a corporation or a partnership with a permanent place of business in California, OR",
     "3. The seller, who is an individual, trust, estate, partnership, or a corporation without a permanent place of business in California executes a written certificate, under the penalty of perjury, of any of the following:",
     "A. The California real property being conveyed is the seller’s or decedent’s principal residence, within the meaning of Section 121 of the Internal Revenue Code.",
     "B. The last use of the property being conveyed was use by the transferor as the transferor’s principal residence within the meaning of Section 121 of the Internal Revenue Code.",
     "C. The California real property being conveyed is or will be exchanged for property of like kind, within the meaning of Section 1031 of the Internal Revenue Code, but only to the extent of the amount of gain not required to be recognized for California income tax purposes under Section 1031 of the Internal Revenue Code.",
     "D. The California real property has been compulsorily or involuntarily converted, within the meaning of Section 1033 of the Internal Revenue Code, and that the seller intends to acquire property similar or related in service or use so as to be eligible for nonrecognition of gain for California income tax purposes under Section 1033 of the Internal Revenue Code.",
     "E. The California real property transaction will result in a loss or a net gain not required to be recognized for California income tax purposes.",
     "The seller is subject to penalty for knowingly filing a fraudulent certificate for the purpose of avoiding the withholding requirement.”",
     "(3) The real estate escrow person is not liable under this subdivision if the tax due as a result of the disposition of California real property is paid by the original or extended due date of the transferor’s return for the taxable year in which the disposition occurred.",
     "(4) The real estate escrow person or transferee is not liable under paragraph (1) or subdivision (d), if the failure to withhold is the result of his or her reliance, based on good faith and on all the information of which he or she has knowledge, upon a written certificate executed by the transferor under penalty of perjury pursuant to subparagraph (D) of paragraph (3) of subdivision (e) of Section 18662.",
     "(5) Any transferor who for the purpose of avoiding the withholding requirements of subdivision (e) of Section 18662 knowingly executes a false certificate pursuant to that section is liable for twice the amount specified in subdivision (d).",
     "(f) The amount of tax required to be deducted, withheld, and remitted under this article shall be assessed, collected, and paid upon notice and demand. Article 3 (commencing with Section 19031), relating to deficiency assessments, shall not apply with respect to the assessment or collection of any amount due under this article."]
  -- US:1461
  | .withholdingLiability =>
    ["Every person required to deduct and withhold any tax under this chapter is hereby made liable for such tax and is hereby indemnified against the claims and demands of any person for the amount of any payments made in accordance with the provisions of this chapter."]
  -- US:1462
  | .incomeAndCredit =>
    ["Income on which any tax is required to be withheld at the source under this chapter shall be included in the return of the recipient of such income, but any amount of tax so withheld shall be credited against the amount of income tax as computed in such return."]
  -- US:1463
  | .taxAlreadyPaid =>
    ["If—",
     "any person, in violation of the provisions of this chapter, fails to deduct and withhold any tax under this chapter, and",
     "thereafter the tax against which such tax may be credited is paid,",
     "the tax so required to be deducted and withheld shall not be collected from such person; but this section shall in no case relieve such person from liability for interest or any penalties or additions to the tax otherwise applicable in respect of such failure to deduct and withhold."]
  -- US:1464
  | .refundPayee =>
    ["Where there has been an overpayment of tax under this chapter, any refund or credit made under chapter 65 shall be made to the withholding agent unless the amount of such tax was actually withheld by the withholding agent."]
  -- US:33
  | .nonresidentCredit =>
    ["There shall be allowed as a credit against the tax imposed by this subtitle the amount of tax withheld at source under subchapter A of chapter 3 (relating to withholding of tax on nonresident aliens and on foreign corporations)."]
  -- CA:19002@RTC19002.2025735
  | .withheldForYear =>
    ["(a) The amount withheld under Article 5 (commencing with Section 18661) of Chapter 2 or Section 13020 of the Unemployment Insurance Code during any calendar year shall be allowed to the recipient of the income as a credit against the tax for the taxable year with respect to which the amount was withheld.",
     "(b) In the case of a partnership, limited liability company classified as a partnership for California income tax purposes, or S corporation filing a group return as agent for electing nonresident partners or shareholders in accordance with Section 18535, for purposes of this part, the amount withheld under Article 5 (commencing with Section 18661) of Chapter 2 during any taxable year shall be allowed as a credit attributable to the partnership, limited liability company, or S corporation on the group return for the taxable year with respect to which that amount was withheld.",
     "(c) (1) For purposes of Section 19306, any tax actually deducted and withheld during any calendar year under Article 5 (commencing with Section 18661) of Chapter 2 or Section 13020 of the Unemployment Insurance Code shall, in respect of the recipient of the income, be deemed to have been paid on the last day prescribed for filing the return under Article 1 (commencing with Section 18501) or Article 2 (commencing with Section 18601) of Chapter 2 (without regard to any extension of time for filing the return), with respect to which the tax is allowable as a credit under subdivision (a) or (b).",
     "(2) For purposes of Sections 19306 and 19340, any amount paid as estimated tax under Section 19025 or 19136 of this code or Section 13043 of the Unemployment Insurance Code for any taxable year shall be deemed to have been paid on the last day prescribed for filing the return under Article 1 (commencing with Section 18501) or Article 2 (commencing with Section 18601) of Chapter 2 (without regard to any extension of time for filing the return).",
     "(d) Notwithstanding subdivision (b) or (c), for purposes of Section 19306 with respect to any tax deducted and withheld under Article 5 (commencing with Section 18661) of Chapter 2 or Section 13020 of the Unemployment Insurance Code both of the following shall apply:",
     "(1) If a return is filed before the due date for that return, the return shall be considered filed on the due date.",
     "(2) If a tax with respect to an amount paid is paid before the due date for that return, the tax shall be considered paid on the due date.",
     "(e) If any overpayment of income tax is claimed as a credit against estimated tax for the succeeding taxable year, that amount shall be considered as a payment of estimated tax in accordance with Section 19007, for the succeeding taxable year, and no claim for credit or refund of the overpayment shall be allowed for the taxable year in which the overpayment arises.",
     "(f) In the case of a nonresident alien electing to file in a group return pursuant to Section 18537, the amount withheld under Article 5 (commencing with Section 18661) of Chapter 2 or Section 13020 of the Unemployment Insurance Code during any calendar year shall be allowed to the recipient of the income as a credit against the tax for the taxable year with respect to which the amount was withheld."]
  -- US:897
  | .eciLandGain =>
    ["For purposes of this title, gain or loss of a nonresident alien individual or a foreign corporation from the disposition of a United States real property interest shall be taken into account—",
     "in the case of a nonresident alien individual, under section 871(b)(1), or",
     "in the case of a foreign corporation, under section 882(a)(1),",
     "as if the taxpayer were engaged in a trade or business within the United States during the taxable year and as if such gain or loss were effectively connected with such trade or business.",
     "In the case of any nonresident alien individual, the taxable excess for purposes of section 55(b)(1) shall not be less than the lesser of—",
     "the individual’s alternative minimum taxable income (as defined in section 55(b)(1)(D)) for the taxable year, or",
     "the individual’s net United States real property gain for the taxable year.",
     "For purposes of subparagraph (A), the term “net United States real property gain” means the excess of—",
     "the aggregate of the gains for the taxable year from dispositions of United States real property interests, over",
     "the aggregate of the losses for the taxable year from dispositions of such interests.",
     "In the case of an individual, a loss shall be taken into account under subsection (a) only to the extent such loss would be taken into account under section 165(c) (determined without regard to subsection (a) of this section).",
     "For purposes of this section—",
     "Except as provided in subparagraph (B) or subsection (k), the term “United States real property interest” means—",
     "an interest in real property (including an interest in a mine, well, or other natural deposit) located in the United States or the Virgin Islands, and",
     "any interest (other than an interest solely as a creditor) in any domestic corporation unless the taxpayer establishes (at such time and in such manner as the Secretary by regulations prescribes) that such corporation was at no time a United States real property holding corporation during the shorter of—",
     "the period after June 18, 1980 , during which the taxpayer held such interest, or",
     "the 5-year period ending on the date of the disposition of such interest.",
     "The term “United States real property interest” does not include any interest in a corporation if—",
     "as of the date of the disposition of such interest, such corporation did not hold any United States real property interests,",
     "all of the United States real property interests held by such corporation at any time during the shorter of the periods described in subparagraph (A)(ii)—",
     "were disposed of in transactions in which the full amount of the gain (if any) was recognized, or",
     "ceased to be United States real property interests by reason of the application of this subparagraph to 1 or more other corporations, and",
     "neither such corporation nor any predecessor of such corporation was a regulated investment company or a real estate investment trust at any time during the shorter of the periods described in subparagraph (A)(ii).",
     "The term “United States real property holding corporation” means any corporation if—",
     "the fair market value of its United States real property interests equals or exceeds 50 percent of",
     "the fair market value of—",
     "its United States real property interests,",
     "its interests in real property located outside the United States, plus",
     "any other of its assets which are used or held for use in a trade or business.",
     "If any class of stock of a corporation is regularly traded on an established securities market, stock of such class shall be treated as a United States real property interest only in the case of a person who, at some time during the shorter of the periods described in paragraph (1)(A)(ii), held more than 5 percent of such class of stock.",
     "For purposes of determining whether any corporation is a United States real property holding corporation—",
     "Paragraph (1)(A)(ii) shall be applied by substituting “any corporation (whether foreign or domestic)” for “any domestic corporation”.",
     "Under regulations prescribed by the Secretary, assets held by a partnership, trust, or estate shall be treated as held proportionately by its partners or beneficiaries. Any asset treated as held by a partner or beneficiary by reason of this subparagraph which is used or held for use by the partnership, trust, or estate in a trade or business shall be treated as so used or held by the partner or beneficiary. Any asset treated as held by a partner or beneficiary by reason of this subparagraph shall be so treated for purposes of applying this subparagraph successively to partnerships, trusts, or estates which are above the first partnership, trust, or estate in a chain thereof.",
     "Under regulations, for purposes of determining whether any corporation is a United States real property holding corporation, if any corporation (hereinafter in this paragraph referred to as the “first corporation”) holds a controlling interest in a second corporation—",
     "the stock which the first corporation holds in the second corporation shall not be taken into account,",
     "the first corporation shall be treated as holding a portion of each asset of the second corporation equal to the percentage of the fair market value of the stock of the second corporation represented by the stock held by the first corporation, and",
     "any asset treated as held by the first corporation by reason of clause (ii) which is used or held for use by the second corporation in a trade or business shall be treated as so used or held by the first corporation.",
     "Any asset treated as held by the first corporation by reason of the preceding sentence shall be so treated for purposes of applying the preceding sentence successively to corporations which are above the first corporation in a chain of corporations.",
     "For purposes of subparagraph (A), the term “controlling interest” means 50 percent or more of the fair market value of all classes of stock of a corporation.",
     "The term “interest in real property” includes fee ownership and co-ownership of land or improvements thereon, leaseholds of land or improvements thereon, options to acquire land or improvements thereon, and options to acquire leaseholds of land or improvements thereon.",
     "The term “real property” includes movable walls, furnishings, and other personal property associated with the use of the real property.",
     "For purposes of determining under paragraph (3) whether any person holds more than 5 percent of any class of stock and of determining under paragraph (5) whether a person holds a controlling interest in any corporation, section 318(a) shall apply (except that paragraphs (2)(C) and (3)(C) of section 318(a) shall be applied by substituting “5 percent” for “50 percent”).",
     "Except to the extent otherwise provided in regulations, notwithstanding any other provision of this chapter, gain shall be recognized by a foreign corporation on the distribution (including a distribution in liquidation or redemption) of a United States real property interest in an amount equal to the excess of the fair market value of such interest (as of the time of the distribution) over its adjusted basis.",
     "Gain shall not be recognized under paragraph (1)—",
     "if—",
     "at the time of the receipt of the distributed property, the distributee would be subject to taxation under this chapter on a subsequent disposition of the distributed property, and",
     "the basis of the distributed property in the hands of the distributee is no greater than the adjusted basis of such property before the distribution, increased by the amount of gain (if any) recognized by the distributing corporation, or",
     "if such nonrecognition is provided in regulations prescribed by the Secretary under subsection (e)(2).",
     "Except to the extent otherwise provided in subsection (d) and paragraph (2) of this subsection, any nonrecognition provision shall apply for purposes of this section to a transaction only in the case of an exchange of a United States real property interest for an interest the sale of which would be subject to taxation under this chapter.",
     "The Secretary shall prescribe regulations (which are necessary or appropriate to prevent the avoidance of Federal income taxes) providing—",
     "the extent to which nonrecognition provisions shall, and shall not, apply for purposes of this section, and",
     "the extent to which—",
     "transfers of property in reorganization, and",
     "changes in interests in, or distributions from, a partnership, trust, or estate,",
     "shall be treated as sales of property at fair market value.",
     "For purposes of this subsection, the term “nonrecognition provision” means any provision of this title for not recognizing gain or loss.",
     "",
     "Under regulations prescribed by the Secretary, the amount of any money, and the fair market value of any property, received by a nonresident alien individual or foreign corporation in exchange for all or part of its interest in a partnership, trust, or estate shall, to the extent attributable to United States real property interests, be considered as an amount received from the sale or exchange in the United States of such property.",
     "For purposes of this section—",
     "Any distribution by a qualified investment entity to a nonresident alien individual, a foreign corporation, or other qualified investment entity shall, to the extent attributable to gain from sales or exchanges by the qualified investment entity of United States real property interests, be treated as gain recognized by such nonresident alien individual, foreign corporation, or other qualified investment entity from the sale or exchange of a United States real property interest. Notwithstanding the preceding sentence, any distribution by a qualified investment entity to a nonresident alien individual or a foreign corporation with respect to any class of stock which is regularly traded on an established securities market located in the United States shall not be treated as gain recognized from the sale or exchange of a United States real property interest if such individual or corporation did not own more than 5 percent of such class of stock at any time during the 1-year period ending on the date of such distribution.",
     "The term “United States real property interest” does not include any interest in a domestically controlled qualified investment entity.",
     "In the case of a domestically controlled qualified investment entity, rules similar to the rules of subsection (d) shall apply to the foreign ownership percentage of any gain.",
     "The term “qualified investment entity” means—",
     "any real estate investment trust, and",
     "any regulated investment company which is a United States real property holding corporation or which would be a United States real property holding corporation if the exceptions provided in subsections (c)(3) and (h)(2) did not apply to interests in any real estate investment trust or regulated investment company.",
     "The term “domestically controlled qualified investment entity” means any qualified investment entity in which at all times during the testing period less than 50 percent in value of the stock was held directly or indirectly by foreign persons.",
     "The term “foreign ownership percentage” means that percentage of the stock of the qualified investment entity which was held (directly or indirectly) by foreign persons at the time during the testing period during which the direct and indirect ownership of stock by foreign persons was greatest.",
     "The term “testing period” means whichever of the following periods is the shortest:",
     "the period beginning on June 19, 1980 , and ending on the date of the disposition or of the distribution, as the case may be,",
     "the 5-year period ending on the date of the disposition or of the distribution, as the case may be, or",
     "the period during which the qualified investment entity was in existence.",
     "For purposes of determining the holder of stock under subparagraphs (B) and (C)—",
     "in the case of any class of stock of the qualified investment entity which is regularly traded on an established securities market in the United States, a person holding less than 5 percent of such class of stock at all times during the testing period shall be treated as a United States person unless the qualified investment entity has actual knowledge that such person is not a United States person,",
     "any stock in the qualified investment entity held by another qualified investment entity—",
     "any class of stock of which is regularly traded on an established securities market, or",
     "which is a regulated investment company which issues redeemable securities (within the meaning of section 2 of the Investment Company Act of 1940),",
     "shall be treated as held by a foreign person, except that if such other qualified investment entity is domestically controlled (determined after application of this subparagraph), such stock shall be treated as held by a United States person, and",
     "any stock in the qualified investment entity held by any other qualified investment entity not described in subclause (I) or (II) of clause (ii) shall only be treated as held by a United States person in proportion to the stock of such other qualified investment entity which is (or is treated under clause (ii) or (iii) as) held by a United States person.",
     "If an interest in a domestically controlled qualified investment entity is disposed of in an applicable wash sale transaction, the taxpayer shall, for purposes of this section, be treated as having gain from the sale or exchange of a United States real property interest in an amount equal to the portion of the distribution described in subparagraph (B) with respect to such interest which, but for the disposition, would have been treated by the taxpayer as gain from the sale or exchange of a United States real property interest under paragraph (1).",
     "For purposes of this paragraph—",
     "The term “applicable wash sales transaction” means any transaction (or series of transactions) under which a nonresident alien individual, foreign corporation, or qualified investment entity—",
     "disposes of an interest in a domestically controlled qualified investment entity during the 30-day period preceding the ex-dividend date of a distribution which is to be made with respect to the interest and any portion of which, but for the disposition, would have been treated by the taxpayer as gain from the sale or exchange of a United States real property interest under paragraph (1), and",
     "acquires, or enters into a contract or option to acquire, a substantially identical interest in such entity during the 61-day period beginning with the 1st day of the 30-day period described in subclause (I).",
     "For purposes of subclause (II), a nonresident alien individual, foreign corporation, or qualified investment entity shall be treated as having acquired any interest acquired by a person related (within the meaning of section 267(b) or 707(b)(1)) to the individual, corporation, or entity, and any interest which such person has entered into any contract or option to acquire.",
     "Subparagraph (A) shall apply to—",
     "any substitute dividend payment (within the meaning of section 861), or",
     "any other similar payment specified in regulations which the Secretary determines necessary to prevent avoidance of the purposes of this paragraph.",
     "The portion of any such payment treated by the taxpayer as gain from the sale or exchange of a United States real property interest under subparagraph (A) by reason of this clause shall be equal to the portion of the distribution such payment is in lieu of which would have been so treated but for the transaction giving rise to such payment.",
     "A transaction shall not be treated as an applicable wash sales transaction if the nonresident alien individual, foreign corporation, or qualified investment entity receives the distribution described in clause (i)(I) with respect to either the interest which was disposed of, or acquired, in the transaction.",
     "A transaction shall not be treated as an applicable wash sales transaction if it involves the disposition of any class of stock in a qualified investment entity which is regularly traded on an established securities market within the United States but only if the nonresident alien individual, foreign corporation, or qualified investment entity did not own more than 5 percent of such class of stock at any time during the 1-year period ending on the date of the distribution described in clause (i)(I).",
     "If—",
     "a foreign corporation holds a United States real property interest, and",
     "under any treaty obligation of the United States the foreign corporation is entitled to nondiscriminatory treatment with respect to that interest,",
     "then such foreign corporation may make an election to be treated as a domestic corporation for purposes of this section, section 1445, and section 6039C.",
     "Any election under paragraph (1), once made, may be revoked only with the consent of the Secretary.",
     "An election under paragraph (1) may be made only—",
     "if all of the owners of all classes of interests (other than interests solely as a creditor) in the foreign corporation at the time of the election consent to the making of the election and agree that gain, if any, from the disposition of such interest after June 18, 1980 , which would be taken into account under subsection (a) shall be taxable notwithstanding any provision to the contrary in a treaty to which the United States is a party, and",
     "subject to such other conditions as the Secretary may prescribe by regulations with respect to the corporation or its shareholders.",
     "In the case of a class of interest (other than an interest solely as a creditor) which is regularly traded on an established securities market, the consent described in subparagraph (A) need only be made by any person if such person held more than 5 percent of such class of interest at some time during the shorter of the periods described in subsection (c)(1)(A)(ii). The constructive ownership rules of subsection (c)(6)(C) shall apply in determining whether a person held more than 5 percent of a class of interest.",
     "The election provided by paragraph (1) shall be the exclusive remedy for any person claiming discriminatory treatment with respect to this section, section 1445, and section 6039C.",
     "Except to the extent otherwise provided in regulations, gain shall be recognized by a nonresident alien individual or foreign corporation on the transfer of a United States real property interest to a foreign corporation if the transfer is made as paid in surplus or as a contribution to capital, in the amount of the excess of—",
     "the fair market value of such property transferred, over",
     "the sum of—",
     "the adjusted basis of such property in the hands of the transferor, plus",
     "the amount of gain, if any, recognized to the transferor under any other provision at the time of the transfer.",
     "In the case of any disposition of stock in a real estate investment trust, paragraphs (3) and (6)(C) of subsection (c) shall each be applied by substituting “more than 10 percent” for “more than 5 percent”.",
     "In the case of any distribution from a real estate investment trust, subsection (h)(1) shall be applied by substituting “10 percent” for “5 percent”.",
     "Except as provided in subparagraph (B)—",
     "stock of a real estate investment trust which is held directly (or indirectly through 1 or more partnerships) by a qualified shareholder shall not be treated as a United States real property interest, and",
     "notwithstanding subsection (h)(1), any distribution to a qualified shareholder shall not be treated as gain recognized from the sale or exchange of a United States real property interest to the extent the stock of the real estate investment trust held by such qualified shareholder is not treated as a United States real property interest under clause (i).",
     "In the case of a qualified shareholder with one or more applicable investors—",
     "subparagraph (A)(i) shall not apply to the applicable percentage of the stock of the real estate investment trust held by the qualified shareholder, and",
     "the applicable percentage of the amounts realized by the qualified shareholder with respect to any disposition of stock in the real estate investment trust or with respect to any distribution from the real estate investment trust attributable to gain from sales or exchanges of a United States real property interest shall be treated as amounts realized from the disposition of United States real property interests.",
     "If a distribution by a real estate investment trust is treated as a sale or exchange of stock under section 301(c)(3), 302, or 331 with respect to a qualified shareholder—",
     "in the case of an applicable investor, subparagraph (B) shall apply with respect to such distribution, and",
     "in the case of any other person, such distribution shall be treated under section 857(b)(3)(F) 1 1 See References in Text note below. as a dividend from a real estate investment trust notwithstanding any other provision of this title.",
     "For purposes of this subsection, the term “applicable investor” means, with respect to any qualified shareholder holding stock in a real estate investment trust, a person (other than a qualified shareholder) which—",
     "holds an interest (other than an interest solely as a creditor) in such qualified shareholder, and",
     "holds more than 10 percent of the stock of such real estate investment trust (whether or not by reason of the person’s ownership interest in the qualified shareholder).",
     "For purposes of subparagraphs (B)(i) and (D), the constructive ownership rules under subsection (c)(6)(C) shall apply.",
     "For purposes of subparagraph (B), the term “applicable percentage” means the percentage of the value of the interests (other than interests held solely as a creditor) in the qualified shareholder held by applicable investors.",
     "For purposes of this subsection—",
     "The term “qualified shareholder” means a foreign person which—",
     "is eligible for benefits of a comprehensive income tax treaty with the United States which includes an exchange of information program and the principal class of interests of which is listed and regularly traded on 1 or more recognized stock exchanges (as defined in such comprehensive income tax treaty), or",
     "is a foreign partnership that is created or organized under foreign law as a limited partnership in a jurisdiction that has an agreement for the exchange of information with respect to taxes with the United States and has a class of limited partnership units which is regularly traded on the New York Stock Exchange or Nasdaq Stock Market and such class of limited partnership units value is greater than 50 percent of the value of all the partnership units,",
     "is a qualified collective investment vehicle, and",
     "maintains records on the identity of each person who, at any time during the foreign person’s taxable year, holds directly 5 percent or more of the class of interest described in subclause (I) or (II) of clause (i), as the case may be.",
     "For purposes of this subsection, the term “qualified collective investment vehicle” means a foreign person—",
     "which—",
     "is eligible for benefits under the comprehensive income tax treaty described in subparagraph (A)(i)(I), but only if the dividends article of such treaty imposes conditions on the benefits allowable in the case of dividends paid by a real estate investment trust, and",
     "is eligible under such treaty for a reduced rate of withholding with respect to ordinary dividends paid by a real estate investment trust even if such person holds more than 10 percent of the stock of such real estate investment trust,",
     "which—",
     "is a publicly traded partnership (as defined in section 7704(b)) to which subsection (a) of section 7704 does not apply,",
     "is a withholding foreign partnership for purposes of chapters 3, 4, and 61, and",
     "if such foreign partnership were a domestic corporation, would be a United States real property holding corporation (determined without regard to paragraph (1)) at any time during the 5-year period ending on the date of disposition of, or distribution with respect to, such partnership’s interests in a real estate investment trust, or",
     "which is designated as a qualified collective investment vehicle by the Secretary and is either—",
     "fiscally transparent within the meaning of section 894, or",
     "required to include dividends in its gross income, but entitled to a deduction for distributions to persons holding interests (other than interests solely as a creditor) in such foreign person.",
     "For the purposes of this subsection, in the case of an applicable investor who is a nonresident alien individual or a foreign corporation and is a partner in a partnership that is a qualified shareholder, if such partner’s proportionate share of USRPI gain for the taxable year exceeds such partner’s distributive share of USRPI gain for the taxable year, then",
     "such partner’s distributive share of the amount of gain taken into account under subsection (a)(1) by the partner for the taxable year (determined without regard to this paragraph) shall be increased by the amount of such excess, and",
     "such partner’s distributive share of items of income or gain for the taxable year that are not treated as gain taken into account under subsection (a)(1) (determined without regard to this paragraph) shall be decreased (but not below zero) by the amount of such excess.",
     "For the purposes of this paragraph, the term “USRPI gain” means the excess (if any) of—",
     "the sum of—",
     "any gain recognized from the disposition of a United States real property interest, and",
     "any distribution by a real estate investment trust that is treated as gain recognized from the sale or exchange of a United States real property interest, over",
     "any loss recognized from the disposition of a United States real property interest.",
     "For purposes of this paragraph, an applicable investor’s proportionate share of USRPI gain shall be determined on the basis of such investor’s share of partnership items of income or gain (excluding gain allocated under section 704(c)), whichever results in the largest proportionate share. If the investor’s share of partnership items of income or gain (excluding gain allocated under section 704(c)) may vary during the period such investor is a partner in the partnership, such share shall be the highest share such investor may receive.",
     "For purposes of this section, a qualified foreign pension fund shall not be treated as a nonresident alien individual or a foreign corporation. For purposes of the preceding sentence, an entity all the interests of which are held by a qualified foreign pension fund shall be treated as such a fund.",
     "For purposes of this subsection, the term “qualified foreign pension fund” means any trust, corporation, or other organization or arrangement—",
     "which is created or organized under the law of a country other than the United States,",
     "which is established—",
     "by such country (or one or more political subdivisions thereof) to provide retirement or pension benefits to participants or beneficiaries that are current or former employees (including self-employed individuals) or persons designated by such employees, as a result of services rendered by such employees to their employers, or",
     "by one or more employers to provide retirement or pension benefits to participants or beneficiaries that are current or former employees (including self-employed individuals) or persons designated by such employees in consideration for services rendered by such employees to such employers,",
     "which does not have a single participant or beneficiary with a right to more than five percent of its assets or income,",
     "which is subject to government regulation and with respect to which annual information about its beneficiaries is provided, or is otherwise available, to the relevant tax authorities in the country in which it is established or operates, and",
     "with respect to which, under the laws of the country in which it is established or operates—",
     "contributions to such trust, corporation, organization, or arrangement which would otherwise be subject to tax under such laws are deductible or excluded from the gross income of such entity or arrangement or taxed at a reduced rate, or",
     "taxation of any investment income of such trust, corporation, organization or arrangement is deferred, or such income is excluded from the gross income of such entity or arrangement or is taxed at a reduced rate.",
     "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out the purposes of this subsection."]
  -- US:871
  | .foreignIncomeSale =>
    ["Except as provided in subsection (h), there is hereby imposed for each taxable year a tax of 30 percent of the amount received from sources within the United States by a nonresident alien individual as—",
     "interest (other than original issue discount as defined in section 1273), dividends, rents, salaries, wages, premiums, annuities, compensations, remunerations, emoluments, and other fixed or determinable annual or periodical gains, profits, and income,",
     "gains described in subsection (b) or (c) of section 631,",
     "in the case of—",
     "a sale or exchange of an original issue discount obligation, the amount of the original issue discount accruing while such obligation was held by the nonresident alien individual (to the extent such discount was not theretofore taken into account under clause (ii)), and",
     "a payment on an original issue discount obligation, an amount equal to the original issue discount accruing while such obligation was held by the nonresident alien individual (except that such original issue discount shall be taken into account under this clause only to the extent such discount was not theretofore taken into account under this clause and only to the extent that the tax thereon does not exceed the payment less the tax imposed by subparagraph (A) thereon), and",
     "gains from the sale or exchange after October 4, 1966 , of patents, copyrights, secret processes and formulas, good will, trademarks, trade brands, franchises, and other like property, or of any interest in any such property, to the extent such gains are from payments which are contingent on the productivity, use, or disposition of the property or interest sold or exchanged,",
     "but only to the extent the amount so received is not effectively connected with the conduct of a trade or business within the United States.",
     "In the case of a nonresident alien individual present in the United States for a period or periods aggregating 183 days or more during the taxable year, there is hereby imposed for such year a tax of 30 percent of the amount by which his gains, derived from sources within the United States, from the sale or exchange at any time during such year of capital assets exceed his losses, allocable to sources within the United States, from the sale or exchange at any time during such year of capital assets. For purposes of this paragraph, gains and losses shall be taken into account only if, and to the extent that, they would be recognized and taken into account if such gains and losses were effectively connected with the conduct of a trade or business within the United States, except that such gains and losses shall be determined without regard to section 1202 and such losses shall be determined without the benefits of the capital loss carryover provided in section 1212. Any gain or loss which is taken into account in determining the tax under paragraph (1) or subsection (b) shall not be taken into account in determining the tax under this paragraph. For purposes of the 183-day requirement of this paragraph, a nonresident alien individual not engaged in trade or business within the United States who has not established a taxable year for any prior period shall be treated as having a taxable year which is the calendar year.",
     "For purposes of this section and section 1441—",
     "85 percent of any social security benefit (as defined in section 86(d)) shall be included in gross income (notwithstanding section 207 of the Social Security Act), and",
     "section 86 shall not apply.",
     "A nonresident alien individual engaged in trade or business within the United States during the taxable year shall be taxable as provided in section 1 or 55 on his taxable income which is effectively connected with the conduct of a trade or business within the United States.",
     "In determining taxable income for purposes of paragraph (1), gross income includes only gross income which is effectively connected with the conduct of a trade or business within the United States.",
     "For purposes of this section, a nonresident alien individual who (without regard to this subsection) is not engaged in trade or business within the United States and who is temporarily present in the United States as a nonimmigrant under subparagraph (F), (J), (M), or (Q) of section 101(a)(15) of the Immigration and Nationality Act, as amended ( 8 U.S.C. 1101(a)(15)(F) , (J), (M), or (Q)), shall be treated as a nonresident alien individual engaged in trade or business within the United States, and any income described in the second sentence of section 1441(b) which is received by such individual shall, to the extent derived from sources within the United States, be treated as effectively connected with the conduct of a trade or business within the United States.",
     "A nonresident alien individual who during the taxable year derives any income—",
     "from real property held for the production of income and located in the United States, or from any interest in such real property, including (i) gains from the sale or exchange of such real property or an interest therein, (ii) rents or royalties from mines, wells, or other natural deposits, and (iii) gains described in section 631(b) or (c), and",
     "which, but for this subsection, would not be treated as income which is effectively connected with the conduct of a trade or business within the United States,",
     "may elect for such taxable year to treat all such income as income which is effectively connected with the conduct of a trade or business within the United States. In such case, such income shall be taxable as provided in subsection (b)(1) whether or not such individual is engaged in trade or business within the United States during the taxable year. An election under this paragraph for any taxable year shall remain in effect for all subsequent taxable years, except that it may be revoked with the consent of the Secretary with respect to any taxable year.",
     "If an election has been made under paragraph (1) and such election has been revoked, a new election may not be made under such paragraph for any taxable year before the 5th taxable year which begins after the first taxable year for which such revocation is effective, unless the Secretary consents to such new election.",
     "An election under paragraph (1), and any revocation of such an election, may be made only in such manner and at such time as the Secretary may by regulations prescribe.",
     "",
     "For purposes of this section, gross income does not include any amount received as an annuity under a qualified annuity plan described in section 403(a)(1), or from a qualified trust described in section 401(a) which is exempt from tax under section 501(a), if—",
     "all of the personal services by reason of which the annuity is payable were either—",
     "personal services performed outside the United States by an individual who, at the time of performance of such personal services, was a nonresident alien, or",
     "personal services described in section 864(b)(1) performed within the United States by such individual, and",
     "at the time the first amount is paid as an annuity under the annuity plan or by the trust, 90 percent or more of the employees for whom contributions or benefits are provided under such annuity plan, or under the plan or plans of which the trust is a part, are citizens or residents of the United States.",
     "Income received during the taxable year which would be excluded from gross income under this subsection but for the requirement of paragraph (1)(B) shall not be included in gross income if—",
     "the recipient’s country of residence grants a substantially equivalent exclusion to residents and citizens of the United States; or",
     "the recipient’s country of residence is a beneficiary developing country under title V of the Trade Act of 1974 ( 19 U.S.C. 2461 et seq.).",
     "For purposes of this section and section 881—",
     "Except as provided in subparagraph (B), the term “original issue discount obligation” means any bond or other evidence of indebtedness having original issue discount (within the meaning of section 1273).",
     "The term “original issue discount obligation” shall not include—",
     "Any obligation payable 183 days or less from the date of original issue (without regard to the period held by the taxpayer).",
     "Any obligation the interest on which is exempt from tax under section 103 or under any other provision of law without regard to the identity of the holder.",
     "The determination of the amount of the original issue discount which accrues during any period shall be made under the rules of section 1272 (or the corresponding provisions of prior law) without regard to any exception for short-term obligations.",
     "Except to the extent provided in regulations prescribed by the Secretary, the determination of whether any amount described in subsection (a)(1)(C) is from sources within the United States shall be made at the time of the payment (or sale or exchange) as if such payment (or sale or exchange) involved the payment of interest.",
     "The provisions of section 1286 (relating to the treatment of stripped bonds and stripped coupons as obligations with original issue discount) shall apply for purposes of this section.",
     "In the case of any portfolio interest received by a nonresident individual from sources within the United States, no tax shall be imposed under paragraph (1)(A) or (1)(C) of subsection (a).",
     "For purposes of this subsection, the term “portfolio interest” means any interest (including original issue discount) which—",
     "would be subject to tax under subsection (a) but for this subsection, and",
     "is paid on an obligation—",
     "which is in registered form, and",
     "with respect to which—",
     "the United States person who would otherwise be required to deduct and withhold tax from such interest under section 1441(a) receives a statement (which meets the requirements of paragraph (5)) that the beneficial owner of the obligation is not a United States person, or",
     "the Secretary has determined that such a statement is not required in order to carry out the purposes of this subsection.",
     "For purposes of this subsection—",
     "The term “portfolio interest” shall not include any interest described in paragraph (2) which is received by a 10-percent shareholder.",
     "The term “10-percent shareholder” means—",
     "in the case of an obligation issued by a corporation, any person who owns 10 percent or more of the total combined voting power of all classes of stock of such corporation entitled to vote, or",
     "in the case of an obligation issued by a partnership, any person who owns 10 percent or more of the capital or profits interest in such partnership.",
     "For purposes of determining ownership of stock under subparagraph (B)(i) the rules of section 318(a) shall apply, except that—",
     "section 318(a)(2)(C) shall be applied without regard to the 50-percent limitation therein,",
     "section 318(a)(3)(C) shall be applied—",
     "without regard to the 50-percent limitation therein; and",
     "in any case where such section would not apply but for subclause (I), by considering a corporation as owning the stock (other than stock in such corporation) which is owned by or for any shareholder of such corporation in that proportion which the value of the stock which such shareholder owns in such corporation bears to the value of all stock in such corporation, and",
     "any stock which a person is treated as owning after application of section 318(a)(4) shall not, for purposes of applying paragraphs (2) and (3) of section 318(a), be treated as actually owned by such person.",
     "Under regulations prescribed by the Secretary, rules similar to the rules of the preceding sentence shall be applied in determining the ownership of the capital or profits interest in a partnership for purposes of subparagraph (B)(ii).",
     "For purposes of this subsection—",
     "Except as otherwise provided in this paragraph, the term “portfolio interest” shall not include—",
     "any interest if the amount of such interest is determined by reference to—",
     "any receipts, sales or other cash flow of the debtor or a related person,",
     "any income or profits of the debtor or a related person,",
     "any change in value of any property of the debtor or a related person, or",
     "any dividend, partnership distributions, or similar payments made by the debtor or a related person, or",
     "any other type of contingent interest that is identified by the Secretary by regulation, where a denial of the portfolio interest exemption is necessary or appropriate to prevent avoidance of Federal income tax.",
     "The term “related person” means any person who is related to the debtor within the meaning of section 267(b) or 707(b)(1), or who is a party to any arrangement undertaken for a purpose of avoiding the application of this paragraph.",
     "Subparagraph (A)(i) shall not apply to—",
     "any amount of interest solely by reason of the fact that the timing of any interest or principal payment is subject to a contingency,",
     "any amount of interest solely by reason of the fact that the interest is paid with respect to nonrecourse or limited recourse indebtedness,",
     "any amount of interest all or substantially all of which is determined by reference to any other amount of interest not described in subparagraph (A) (or by reference to the principal amount of indebtedness on which such other interest is paid),",
     "any amount of interest solely by reason of the fact that the debtor or a related person enters into a hedging transaction to manage the risk of interest rate or currency fluctuations with respect to such interest,",
     "any amount of interest determined by reference to—",
     "changes in the value of property (including stock) that is actively traded (within the meaning of section 1092(d)) other than property described in section 897(c)(1) or (g),",
     "the yield on property described in subclause (I), other than a debt instrument that pays interest described in subparagraph (A), or stock or other property that represents a beneficial interest in the debtor or a related person, or",
     "changes in any index of the value of property described in subclause (I) or of the yield on property described in subclause (II), and",
     "any other type of interest identified by the Secretary by regulation.",
     "Subparagraph (A) shall not apply to any interest paid or accrued with respect to any indebtedness with a fixed term—",
     "which was issued on or before April 7, 1993 , or",
     "which was issued after such date pursuant to a written binding contract in effect on such date and at all times thereafter before such indebtedness was issued.",
     "A statement with respect to any obligation meets the requirements of this paragraph if such statement is made by—",
     "the beneficial owner of such obligation, or",
     "a securities clearing organization, a bank, or other financial institution that holds customers’ securities in the ordinary course of its trade or business.",
     "The preceding sentence shall not apply to any statement with respect to payment of interest on any obligation by any person if, at least one month before such payment, the Secretary has published a determination that any statement from such person (or any class including such person) does not meet the requirements of this paragraph.",
     "If the Secretary determines that the exchange of information between the United States and a foreign country is inadequate to prevent evasion of the United States income tax by United States persons, the Secretary may provide in writing (and publish a statement) that the provisions of this subsection shall not apply to payments of interest to any person within such foreign country (or payments addressed to, or for the account of, persons within such foreign country) during the period—",
     "beginning on the date specified by the Secretary, and",
     "ending on the date that the Secretary determines that the exchange of information between the United States and the foreign country is adequate to prevent the evasion of United States income tax by United States persons.",
     "Subparagraph (A) shall not apply to the payment of interest on any obligation which is issued on or before the date of the publication of the Secretary’s determination under such subparagraph.",
     "For purposes of this subsection, the term “registered form” has the same meaning given such term by section 163(f).",
     "No tax shall be imposed under paragraph (1)(A) or (1)(C) of subsection (a) on any amount described in paragraph (2).",
     "The amounts described in this paragraph are as follows:",
     "Interest on deposits, if such interest is not effectively connected with the conduct of a trade or business within the United States.",
     "The active foreign business percentage of—",
     "any dividend paid by an existing 80/20 company, and",
     "any interest paid by an existing 80/20 company.",
     "Income derived by a foreign central bank of issue from bankers’ acceptances.",
     "Dividends paid by a foreign corporation which are treated under section 861(a)(2)(B) as income from sources within the United States.",
     "For purposes of paragraph (2), the term “deposits” means amounts which are—",
     "deposits with persons carrying on the banking business,",
     "deposits or withdrawable accounts with savings institutions chartered and supervised as savings and loan or similar associations under Federal or State law, but only to the extent that amounts paid or credited on such deposits or accounts are deductible under section 591 (determined without regard to sections 265 and 291) in computing the taxable income of such institutions, and",
     "amounts held by an insurance company under an agreement to pay interest thereon.",
     "No tax shall be imposed under paragraph (1)(A) of subsection (a) on the proceeds from a wager placed in any of the following games: blackjack, baccarat, craps, roulette, or big-6 wheel. The preceding sentence shall not apply in any case where the Secretary determines by regulation that the collection of the tax is administratively feasible.",
     "Except as provided in subparagraph (B), no tax shall be imposed under paragraph (1)(A) of subsection (a) on any interest-related dividend received from a regulated investment company which meets the requirements of section 852(a) for the taxable year with respect to which the dividend is paid.",
     "Subparagraph (A) shall not apply—",
     "to any interest-related dividend received from a regulated investment company by a person to the extent such dividend is attributable to interest (other than interest described in subparagraph (E)(i) or (iii)) received by such company on indebtedness issued by such person or by any corporation or partnership with respect to which such person is a 10-percent shareholder,",
     "to any interest-related dividend with respect to stock of a regulated investment company unless the person who would otherwise be required to deduct and withhold tax from such dividend under chapter 3 receives a statement (which meets requirements similar to the requirements of subsection (h)(5)) that the beneficial owner of such stock is not a United States person, and",
     "to any interest-related dividend paid to any person within a foreign country (or any interest-related dividend payment addressed to, or for the account of, persons within such foreign country) during any period described in subsection (h)(6) with respect to such country.",
     "Clause (iii) shall not apply to any dividend with respect to any stock which was acquired on or before the date of the publication of the Secretary’s determination under subsection (h)(6).",
     "For purposes of this paragraph—",
     "Except as provided in clause (ii), an interest related dividend is any dividend, or part thereof, which is reported by the company as an interest related dividend in written statements furnished to its shareholders.",
     "If the aggregate reported amount with respect to the company for any taxable year exceeds the qualified net interest income of the company for such taxable year, an interest related dividend is the excess of—",
     "the reported interest related dividend amount, over",
     "the excess reported amount which is allocable to such reported interest related dividend amount.",
     "Except as provided in subclause (II), the excess reported amount (if any) which is allocable to the reported interest related dividend amount is that portion of the excess reported amount which bears the same ratio to the excess reported amount as the reported interest related dividend amount bears to the aggregate reported amount.",
     "In the case of any taxable year which does not begin and end in the same calendar year, if the post-December reported amount equals or exceeds the excess reported amount for such taxable year, subclause (I) shall be applied by substituting “post-December reported amount” for “aggregate reported amount” and no excess reported amount shall be allocated to any dividend paid on or before December 31 of such taxable year.",
     "For purposes of this subparagraph—",
     "The term “reported interest related dividend amount” means the amount reported to its shareholders under clause (i) as an interest related dividend.",
     "The term “excess reported amount” means the excess of the aggregate reported amount over the qualified net interest income of the company for the taxable year.",
     "The term “aggregate reported amount” means the aggregate amount of dividends reported by the company under clause (i) as interest related dividends for the taxable year (including interest related dividends paid after the close of the taxable year described in section 855).",
     "The term “post-December reported amount” means the aggregate reported amount determined by taking into account only dividends paid after December 31 of the taxable year.",
     "For purposes of subparagraph (C), the term “qualified net interest income” means the qualified interest income of the regulated investment company reduced by the deductions properly allocable to such income.",
     "For purposes of subparagraph (D), the term “qualified interest income” means the sum of the following amounts derived by the regulated investment company from sources within the United States:",
     "Any amount includible in gross income as original issue discount (within the meaning of section 1273) on an obligation payable 183 days or less from the date of original issue (without regard to the period held by the company).",
     "Any interest includible in gross income (including amounts recognized as ordinary income in respect of original issue discount or market discount or acquisition discount under part V of subchapter P and such other amounts as regulations may provide) on an obligation which is in registered form; except that this clause shall not apply to—",
     "any interest on an obligation issued by a corporation or partnership if the regulated investment company is a 10-percent shareholder in such corporation or partnership, and",
     "any interest which is treated as not being portfolio interest under the rules of subsection (h)(4).",
     "Any interest referred to in subsection (i)(2)(A) (without regard to the trade or business of the regulated investment company).",
     "Any interest-related dividend includable in gross income with respect to stock of another regulated investment company.",
     "For purposes of this paragraph, the term “10-percent shareholder” has the meaning given such term by subsection (h)(3)(B).",
     "Except as provided in subparagraph (B), no tax shall be imposed under paragraph (1)(A) of subsection (a) on any short-term capital gain dividend received from a regulated investment company which meets the requirements of section 852(a) for the taxable year with respect to which the dividend is paid.",
     "Subparagraph (A) shall not apply in the case of any nonresident alien individual subject to tax under subsection (a)(2).",
     "For purposes of this paragraph—",
     "Except as provided in clause (ii), the term “short-term capital gain dividend” means any dividend, or part thereof, which is reported by the company as a short-term capital gain dividend in written statements furnished to its shareholders.",
     "If the aggregate reported amount with respect to the company for any taxable year exceeds the qualified short-term gain of the company for such taxable year, the term “short-term capital gain dividend” means the excess of—",
     "the reported short-term capital gain dividend amount, over",
     "the excess reported amount which is allocable to such reported short-term capital gain dividend amount.",
     "Except as provided in subclause (II), the excess reported amount (if any) which is allocable to the reported short-term capital gain dividend amount is that portion of the excess reported amount which bears the same ratio to the excess reported amount as the reported short-term capital gain dividend amount bears to the aggregate reported amount.",
     "In the case of any taxable year which does not begin and end in the same calendar year, if the post-December reported amount equals or exceeds the excess reported amount for such taxable year, subclause (I) shall be applied by substituting “post-December reported amount” for “aggregate reported amount” and no excess reported amount shall be allocated to any dividend paid on or before December 31 of such taxable year.",
     "For purposes of this subparagraph—",
     "The term “reported short-term capital gain dividend amount” means the amount reported to its shareholders under clause (i) as a short-term capital gain dividend.",
     "The term “excess reported amount” means the excess of the aggregate reported amount over the qualified short-term gain of the company for the taxable year.",
     "The term “aggregate reported amount” means the aggregate amount of dividends reported by the company under clause (i) as short-term capital gain dividends for the taxable year (including short-term capital gain dividends paid after the close of the taxable year described in section 855).",
     "The term “post-December reported amount” means the aggregate reported amount determined by taking into account only dividends paid after December 31 of the taxable year.",
     "For purposes of subparagraph (C), the term “qualified short-term gain” means the excess of the net short-term capital gain of the regulated investment company for the taxable year over the net long-term capital loss (if any) of such company for such taxable year. For purposes of this subparagraph, the net short-term capital gain of the regulated investment company shall be computed by treating any short-term capital gain dividend includible in gross income with respect to stock of another regulated investment company as a short-term capital gain.",
     "In the case of a distribution to which section 897 does not apply by reason of the second sentence of section 897(h)(1), the amount which would be treated as a short-term capital gain dividend to the shareholder (without regard to this subparagraph)—",
     "shall not be treated as a short-term capital gain dividend, and",
     "shall be included in such shareholder’s gross income as a dividend from the regulated investment company.",
     "For purposes of this subsection and subsection (i)(2)(B)—",
     "The term “existing 80/20 company” means any corporation if—",
     "such corporation met the 80-percent foreign business requirements of section 861(c)(1) (as in effect before the date of the enactment of this subsection) for such corporation’s last taxable year beginning before January 1, 2011 ,",
     "such corporation meets the 80-percent foreign business requirements of subparagraph (B) with respect to each taxable year after the taxable year referred to in clause (i), and",
     "there has not been an addition of a substantial line of business with respect to such corporation after the date of the enactment of this subsection.",
     "Except as provided in clause (iv), a corporation meets the 80-percent foreign business requirements of this subparagraph if it is shown to the satisfaction of the Secretary that at least 80 percent of the gross income from all sources of such corporation for the testing period is active foreign business income.",
     "For purposes of clause (i), the term “active foreign business income” means gross income which—",
     "is derived from sources outside the United States (as determined under this subchapter), and",
     "is attributable to the active conduct of a trade or business in a foreign country or possession of the United States.",
     "For purposes of this subsection, the term “testing period” means the 3-year period ending with the close of the taxable year of the corporation preceding the payment (or such part of such period as may be applicable). If the corporation has no gross income for such 3-year period (or part thereof), the testing period shall be the taxable year in which the payment is made.",
     "In the case of a taxable year for which the testing period includes 1 or more taxable years beginning before January 1, 2011 —",
     "a corporation meets the 80-percent foreign business requirements of this subparagraph if and only if the weighted average of—",
     "the percentage of the corporation’s gross income from all sources that is active foreign business income (as defined in subparagraph (B) of section 861(c)(1) (as in effect before the date of the enactment of this subsection)) for the portion of the testing period that includes taxable years beginning before January 1, 2011 , and",
     "the percentage of the corporation’s gross income from all sources that is active foreign business income (as defined in clause (ii) of this subparagraph) for the portion of the testing period, if any, that includes taxable years beginning on or after January 1, 2011 ,",
     "is at least 80 percent, and",
     "the active foreign business percentage for such taxable year shall equal the weighted average percentage determined under subclause (I).",
     "Except as provided in paragraph (1)(B)(iv), the term “active foreign business percentage” means, with respect to any existing 80/20 company, the percentage which—",
     "the active foreign business income of such company for the testing period, is of",
     "the gross income of such company for the testing period from all sources.",
     "For purposes of applying paragraph (1) (other than subparagraphs (A)(i) and (B)(iv) thereof) and paragraph (2)—",
     "The corporation referred to in paragraph (1)(A) and all of such corporation’s subsidiaries shall be treated as one corporation.",
     "For purposes of subparagraph (A), the term “subsidiary” means any corporation in which the corporation referred to in subparagraph (A) owns (directly or indirectly) stock meeting the requirements of section 1504(a)(2) (determined by substituting “50 percent” for “80 percent” each place it appears and without regard to section 1504(b)(3)).",
     "The Secretary may issue such regulations or other guidance as is necessary or appropriate to carry out the purposes of this section, including regulations or other guidance which provide for the proper application of the aggregation rules described in paragraph (3).",
     "For purposes of subsection (a), sections 881 and 4948(a), and chapters 3 and 4, a dividend equivalent shall be treated as a dividend from sources within the United States.",
     "For purposes of this subsection, the term “dividend equivalent” means—",
     "any substitute dividend made pursuant to a securities lending or a sale-repurchase transaction that (directly or indirectly) is contingent upon, or determined by reference to, the payment of a dividend from sources within the United States,",
     "any payment made pursuant to a specified notional principal contract that (directly or indirectly) is contingent upon, or determined by reference to, the payment of a dividend from sources within the United States, and",
     "any other payment determined by the Secretary to be substantially similar to a payment described in subparagraph (A) or (B).",
     "For purposes of this subsection, the term “specified notional principal contract” means—",
     "any notional principal contract if—",
     "in connection with entering into such contract, any long party to the contract transfers the underlying security to any short party to the contract,",
     "in connection with the termination of such contract, any short party to the contract transfers the underlying security to any long party to the contract,",
     "the underlying security is not readily tradable on an established securities market,",
     "in connection with entering into such contract, the underlying security is posted as collateral by any short party to the contract with any long party to the contract, or",
     "such contract is identified by the Secretary as a specified notional principal contract,",
     "in the case of payments made after the date which is 2 years after the date of the enactment of this subsection, any notional principal contract unless the Secretary determines that such contract is of a type which does not have the potential for tax avoidance.",
     "For purposes of paragraph (3)(A)—",
     "The term “long party” means, with respect to any underlying security of any notional principal contract, any party to the contract which is entitled to receive any payment pursuant to such contract which is contingent upon, or determined by reference to, the payment of a dividend from sources within the United States with respect to such underlying security.",
     "The term “short party” means, with respect to any underlying security of any notional principal contract, any party to the contract which is not a long party with respect to such underlying security.",
     "The term “underlying security” means, with respect to any notional principal contract, the security with respect to which the dividend referred to in paragraph (2)(B) is paid. For purposes of this paragraph, any index or fixed basket of securities shall be treated as a single security.",
     "For purposes of this subsection, the term “payment” includes any gross amount which is used in computing any net amount which is transferred to or from the taxpayer.",
     "In the case of any chain of dividend equivalents one or more of which is subject to tax under subsection (a) or section 881, the Secretary may reduce such tax, but only to the extent that the taxpayer can establish that such tax has been paid with respect to another dividend equivalent in such chain, or is not otherwise due, or as the Secretary determines is appropriate to address the role of financial intermediaries in such chain. For purposes of this paragraph, a dividend shall be treated as a dividend equivalent.",
     "For purposes of chapters 3 and 4, each person that is a party to any contract or other arrangement that provides for the payment of a dividend equivalent shall be treated as having control of such payment.",
     "For tax treatment of certain amounts distributed by the United States to nonresident alien individuals, see section 402(e)(2).",
     "For taxation of nonresident alien individuals who are expatriate United States citizens, see section 877.",
     "For doubling of tax on citizens of certain foreign countries, see section 891.",
     "For adjustment of tax in case of nationals or residents of certain foreign countries, see section 896.",
     "For withholding of tax at source on nonresident alien individuals, see section 1441.",
     "For election to treat married nonresident alien individual as resident of United States in certain cases, see subsections (g) and (h) of section 6013.",
     "For special tax treatment of gain or loss from the disposition by a nonresident alien individual of a United States real property interest, see section 897."]
  -- CA:110@RTC110.19987831
  | .capitalizedUnit =>
    ["(a) Except as is otherwise provided in Section 110.1, “full cash value” or “fair market value” means the amount of cash or its equivalent that property would bring if exposed for sale in the open market under conditions in which neither buyer nor seller could take advantage of the exigencies of the other, and both the buyer and the seller have knowledge of all of the uses and purposes to which the property is adapted and for which it is capable of being used, and of the enforceable restrictions upon those uses and purposes.",
     "(b) For purposes of determining the “full cash value” or “fair market value” of real property, other than possessory interests, being appraised upon a purchase, “full cash value” or “fair market value” is the purchase price paid in the transaction unless it is established by a preponderance of the evidence that the real property would not have transferred for that purchase price in an open market transaction. The purchase price shall, however, be rebuttably presumed to be the “full cash value” or “fair market value” if the terms of the transaction were negotiated at arms length between a knowledgeable transferor and transferee neither of which could take advantage of the exigencies of the other. “Purchase price,” as used in this section, means the total consideration provided by the purchaser or on the purchaser’s behalf, valued in money, whether paid in money or otherwise. There is a rebuttable presumption that the value of improvements financed by the proceeds of an assessment resulting in a lien imposed on the property by a public entity is reflected in the total consideration, exclusive of that lien amount, involved in the transaction. This presumption may be overcome if the assessor establishes by a preponderance of the evidence that all or a portion of the value of those improvements is not reflected in that consideration. If a single transaction results in a change in ownership of more than one parcel of real property, the purchase price shall be allocated among those parcels and other assets, if any, transferred based on the relative fair market value of each.",
     "(c) For real property, other than possessory interests, the change of ownership statement required pursuant to Section 480, 480.1, or 480.2, or the preliminary change of ownership statement required pursuant to Section 480.4, shall give any information as the board shall prescribe relative to whether the terms of the transaction were negotiated at “arms length.” In the event that the transaction includes property other than real property, the change in ownership statement shall give information as the board shall prescribe disclosing the portion of the purchase price that is allocable to all elements of the transaction. If the taxpayer fails to provide the prescribed information, the rebuttable presumption provided by subdivision (b) shall not apply.",
     "(d) Except as provided in subdivision (e), for purposes of determining the “full cash value” or “fair market value” of any taxable property, all of the following shall apply:",
     "(1) The value of intangible assets and rights relating to the going concern value of a business using taxable property shall not enhance or be reflected in the value of the taxable property.",
     "(2) If the principle of unit valuation is used to value properties that are operated as a unit and the unit includes intangible assets and rights, then the fair market value of the taxable property contained within the unit shall be determined by removing from the value of the unit the fair market value of the intangible assets and rights contained within the unit.",
     "(3) The exclusive nature of a concession, franchise, or similar agreement, whether de jure or de facto, is an intangible asset that shall not enhance the value of taxable property, including real property.",
     "(e) Taxable property may be assessed and valued by assuming the presence of intangible assets or rights necessary to put the taxable property to beneficial or productive use.",
     "(f) For purposes of determining the “full cash value” or “fair market value” of real property, intangible attributes of real property shall be reflected in the value of the real property. These intangible attributes of real property include zoning, location, and other attributes that relate directly to the real property involved."]
  -- CA:212@RTC212.19954986
  | .intangibles =>
    ["(a) Notes, debentures, shares of capital stock, solvent credits, bonds, deeds of trust, mortgages, and any interest in that property are exempt from taxation.",
     "(b) Money kept on hand to be used in the ordinary and regular course of a trade, profession, or business is exempt from taxation.",
     "(c) Intangible assets and rights are exempt from taxation and, except as otherwise provided in the following sentence, the value of intangible assets and rights shall not enhance or be reflected in the value of taxable property. Taxable property may be assessed and valued by assuming the presence of intangible assets or rights necessary to put the taxable property to beneficial or productive use."]
  -- CA:129@RTC129.198614206
  | .unsalableStock =>
    ["“Business inventories” shall include goods intended for sale or lease in the ordinary course of business and shall include raw materials and work in process with respect to such goods. “Business inventories” shall also include animals and crops held primarily for sale or lease, or animals used in the production of food or fiber and feed for such animals.",
     "“Business inventories” shall not include any goods actually leased or rented on the lien date nor shall “business inventories” include business machinery or equipment or office furniture, machines or equipment, except when such property is held for sale or lease in the ordinary course of business. “Business inventories” shall not include any item held for lease which has been or is intended to be used by the lessor prior to or subsequent to the lease. “Business inventories” shall not include goods intended for sale or lease in the ordinary course of business which cannot be legally sold or leased in this state. If goods which cannot be legally sold or leased are not reported by the taxpayer pursuant to Section 441, it shall be conclusively presumed that the value of the goods when discovered is the value of the goods on the preceding lien date.",
     "“Business inventories” shall also include goods held by a licensed contractor and not yet incorporated into real property."]
  -- CA:219@RTC219.19804118
  | .inventoryLevy =>
    ["For the 1980–81 fiscal year and fiscal years thereafter, business inventories are exempt from taxation and the assessor shall not assess business inventories."]
  -- CA:223@RTC223.1968236
  | .growersStock =>
    ["Fruit trees, nut trees, and grapevines of a grower, which are personal property, held on the lien date for subsequent planting in orchard or vineyard form and are planted during the assessment year by the grower shall be exempt from taxation. This section does not apply to plant nurseries."]
  -- CA:130@RTC130.1975224
  | .documentedVessel =>
    ["(a) “Vessel” includes every description of watercraft used or capable of being used as a means of transportation on water, but does not include aircraft.",
     "(b) “Documented vessel” means any vessel which is required to have and does have a valid marine document issued by the Bureau of Customs of the United States or any federal agency successor thereto, except documented yachts of the United States, or is registered with, or licensed by, the Department of Motor Vehicles. “Documented vessel” does not include any vessel exempt from taxation under subdivision (l) of Section 3 of Article XIII of the Constitution of the State of California.",
     "(c) “Vessel of the United States” means a documented vessel, that is, a vessel registered, enrolled and licensed, or licensed under the laws of the United States, except documented yachts of the United States.",
     "(d) “Port of documentation” means the home port of a vessel as shown in the marine document in force and issued to the owner of such vessel by the Bureau of Customs of the United States or any federal agency successor thereto.",
     "(e) “Marine document” includes registry, enrollment and license, and license.",
     "(f) “In this state” means within the exterior limits of the State of California, and includes all territory within these limits owned by, or ceded to, the United States of America.",
     "(g) “Natural resources” consist of both the living resources of the sea and the mineral and other nonliving resources of the seabed and subsoil together with living organisms belonging to sedentary species, which are organisms which, at the harvestable stage, either are immobile on or under the seabed or are unable to move except in constant physical contact with the seabed or the subsoil.",
     "(h) “Oceanographic research vessel” means a vessel which the secretary of the department in which the United States Coast Guard is operating, or his successor, finds is an oceanographic research vessel under the laws of the United States."]
  -- CA:123@RTC123.19849881
  | .taxDebt =>
    ["“Amount of defaulted taxes” on property means the sum of the following amounts:",
     "(a) The amount of taxes which were a lien on the real estate at the time of the declaration of default.",
     "(b) All other unpaid taxes of every description which were a lien on the property for the year of declaration of default and for each year since the declaration of default, as shown on the delinquent rolls for which the time of the declaration of default is past, or, if the property was not assessed for any year, which would be shown on such delinquent roll if it had been assessed in that year; except that the unpaid taxes which would be shown on such delinquent roll if the property had been assessed in any such year shall not be paid if the property was not assessed for any year because of having been acquired by the state or other public agency other than by tax deed. The amount of taxes for any year not assessed shall be based on the valuation required to be made by the assessor on redemption of unassessed property."]
  -- CA:124@RTC124.19849881.1
  | .isCurrentLevy =>
    ["“Current taxes” means taxes which are a lien on property, but which are not included in “amount of defaulted taxes” except that, between a lien date and the time in the same calendar year when property is declared to be tax-defaulted, the taxes becoming a lien on this lien date in such calendar year are not yet “current taxes.”"]
  -- CA:125@RTC125.1939154
  | .rollByLien =>
    ["“Current roll” means the roll containing the property on which current taxes are a lien."]
  -- CA:126@RTC126.19849881.5
  | .taxSold =>
    ["“Tax-defaulted property” is real property which is subject to a lien for taxes which, by operation of law and by declaration of the tax collector, are in default and from which the lien of the taxes for which it was declared tax-defaulted has not been removed. Where used in this division or in any other provision of law,",
     "(a) Any reference to property tax sold or tax deeded to the state shall refer to tax-defaulted property.",
     "(b) Any reference to the sale to the state shall refer to the declaration of default.",
     "(c) Any reference to the deeding to the state shall refer to property which is subject to a power of sale for nonpayment of taxes."]
  -- CA:401.3@RTC401.3.19866089
  | .assessAtLien =>
    ["The assessor shall assess all property subject to general property taxation on the lien date as provided in Articles XIII and XIIIA of the Constitution and any legislative authorization thereunder."]
  -- CA:107@RTC107.19961712
  | .possessionAndSecurity =>
    ["“Possessory interests” means the following:",
     "(a) Possession of, claim to, or right to the possession of land or improvements that is independent, durable, and exclusive of rights held by others in the property, except when coupled with ownership of the land or improvements in the same person. For the purposes of this subdivision:",
     "(1) “Independent” means the ability to exercise authority and exert control over the management or operation of the property or improvements, separate and apart from the policies, statutes, ordinances, rules, and regulations of the public owner of the property or improvements. A possession or use is independent if the possession or operation of the property is sufficiently autonomous to constitute more than a mere agency.",
     "(2) “Durable” means for a determinable period with a reasonable certainty that the use, possession, or claim with respect to the property or improvements will continue for that period.",
     "(3) “Exclusive” means the enjoyment of a beneficial use of land or improvements, together with the ability to exclude from occupancy by means of legal process others who may interfere with that enjoyment. For purposes of this paragraph, “exclusive use” includes the following types of use in property:",
     "(A) Sole occupancy or use of property or improvements.",
     "(B) Use as a cotenant.",
     "(C) Concurrent use by a person who has a primary or prevailing right to use property or improvements at any time.",
     "(D) Concurrent uses by persons making qualitatively different uses of property or improvements.",
     "(E) Concurrent use by persons engaged in similar uses that diminish the quantity or quality of the property or improvements.",
     "(F) Concurrent use that does not diminish the quantity or quality of the property or improvements, if the number of those concurrent use grants is restricted.",
     "A use of property or improvements that does not contain one of the elements in subparagraphs (A) to (F), inclusive, shall be rebuttably presumed to be a nonexclusive use.",
     "(b) Taxable improvements on tax-exempt land.",
     "Any possessory interest may, in the discretion of the county board of supervisors, be considered as sufficient security for the payment of any taxes levied thereon and may be placed on the secured roll.",
     "Leasehold estates for the production of gas, petroleum and other hydrocarbon substances from beneath the surface of the earth, and other rights relating to these substances which constitute incorporeal hereditaments or profits a prendre, are sufficient security for the payment of taxes levied thereon. These estates and rights shall not be classified as possessory interests, but shall be placed on the secured roll.",
     "If the tax on any possessory interest or leasehold estate for the production of gas, petroleum and other hydrocarbon substances is unpaid when any installment of secured taxes become delinquent, the tax collector may use those collection procedures which are available for the collection of assessments on the unsecured roll.",
     "If the tax on any possessory interest or leasehold estate for the production of gas, petroleum and other hydrocarbon substances remains unpaid at the time set for the declaration of default for taxes carried on the secured roll, the possessory interest tax together with any penalty and costs which may be accrued thereon while on the secured roll shall be transferred to the unsecured roll."]
  -- CA:107.4@RTC107.4.20103271
  | .militaryUnit =>
    ["(a) For purposes of paragraph (1) of subdivision (a) of Section 107, there is no independent possession or use of land or improvements if that possession or use is pursuant to a contract that includes, but is not limited to, a long-term lease, for the private construction, renovation, rehabilitation, replacement, management, or maintenance of housing for active duty military personnel or their dependents, or both, if all of the following criteria are met:",
     "(1) The military housing constructed and managed by private contractor is situated on a military facility under military control, and the construction of that housing is performed under military guidelines in the same manner as construction that is performed by the military.",
     "(2) All services normally provided by a municipality are required to be purchased from the military facility or a provider designated by the military.",
     "(3) The private contractor is not given the right and ability to exercise any significant authority and control over the management or operation of the military housing, separate and apart from the rules and regulations of the military.",
     "(4) The number of units, the number of bedrooms per unit, and the unit mix are set by the military, and may not be changed by the contractor without prior approval by the military.",
     "(5) Tenants are designated by a military housing agency.",
     "(6) Financing for the project is subject to the approval of the military in its sole discretion.",
     "(7) Rents charged to military personnel or their dependents are set by the military.",
     "(8) The military controls the distribution of revenues from the project to the private contractor, and the private contractor is allowed only a predetermined profit or fee for constructing the military housing.",
     "(9) Evictions from the housing units are subject to the military justice system.",
     "(10) The military prescribes rules and regulations governing the use and occupancy of the property.",
     "(11) The military has the authority to remove or bar persons from the property.",
     "(12) The military may impose access restrictions on the contractor and its tenants.",
     "(13) Any reduction or, if that amount is unknown, the private contractor’s reasonable estimate of savings, in property taxes on leased property used for military housing under the Military Housing Privatization Initiative (10 U.S.C. Sec. 2871 et seq.) shall inure solely to the benefit of the residents of the military housing through improvements, such as a child care center provided by the private contractor.",
     "(14) The military housing is constructed, renovated, rehabilitated, remodeled, replaced, or managed under the Military Housing Privatization Initiative, or any successor to that law.",
     "(b) This section shall not apply to a military housing unit managed by a private contractor that is rented to a tenant who is an unaffiliated member of the general public.",
     "(1) “Unaffiliated member of the general public” means a person who is not a current member of the military. A housing unit rented to or occupied by a person employed as management or maintenance personnel for the military housing property shall not be considered to be a unit rented to an unaffiliated member of the general public.",
     "(2) The private contractor shall annually notify the assessor by February 15 of any housing units rented to unaffiliated members of the general public as of the immediately preceding lien date. The private contractor shall be responsible for any property taxes on housing units rented to unaffiliated members of the general public.",
     "(c) For purposes of this section, “military facility under military control” means a military base that restricts public access to the military base."]
  -- CA:107.6@RTC107.6.1996108714
  | .contractWarning =>
    ["(a) The state or any local public entity of government, when entering into a written contract with a private party whereby a possessory interest subject to property taxation may be created, shall include, or cause to be included, in that contract, a statement that the property interest may be subject to property taxation if created, and that the party in whom the possessory interest is vested may be subject to the payment of property taxes levied on the interest.",
     "(b) Failure to comply with the requirements of this section shall not be construed to invalidate the contract. The private party may recover damages from the contracting state or local public entity, where the private party can show that without the notice, he or she had no actual knowledge of the existence of a possessory interest tax.",
     "The private party is rebuttably presumed to have no actual knowledge of the existence of a possessory interest tax.",
     "In order to show damages, the private party need not show that he or she would not have entered the contract but for the failure of notice.",
     "(c) For purposes of this section:",
     "(1) “Possessory interest” means any interest described in Section 107.",
     "(2) “Local public entity” shall have the same meaning as that set forth in Section 900.4 of the Government Code and shall include school districts and community college districts.",
     "(3) “State” means the state and any state agency as defined in Section 11000 of the Government Code and Section 89000 of the Education Code.",
     "(4) “Damages” mean the amount of the possessory interest tax for the term of the contract."]
  -- CA:107.8@RTC107.8.199611691
  | .leaseToOwner =>
    ["(a) For purposes of applying subdivision (a) of Section 107 to a lease-leaseback of publicly owned real property, the possession of, claim to, or right to the possession of, land or improvements pursuant to a lease is not independent if the lessee (1) is obligated simultaneously to sublease the property to the public owner of the property for all or substantially all of the lease period, (2) may not exercise authority and exert control over the management or operation of the property separate and apart from the policies, statutes, ordinances, rules and regulations of the public owner, (3) provides as part of the sublease that the public owner has the right to repurchase all of the lessee’s rights in the lease, and (4) cannot receive rent or other amounts from the public owner under the sublease (including any amounts due with respect to any repurchase) the present value of which, at the time the lease is entered into, exceeds the present value of the rent or other amounts payable by the lessee under the lease.",
     "(b) For purposes of subdivision (a), the term “all or substantially all” means at least 85 percent."]
  -- CA:107.10@RTC107.10.20237851
  | .publicTenancy =>
    ["For purposes of paragraph (1) of subdivision (a) of Section 107, there is no independent possession or use of land or improvements if that possession or use is a tenancy in a residential unit of a publicly owned housing project by a low-income household, as defined by Section 50079.5 of the Health and Safety Code, rented at affordable rents as described in Section 50053 of the Health and Safety Code."]
  -- CA:107.1@RTC107.1.1970554
  | .oldGround =>
    ["The full cash value of a possessory interest, when arising out of a lease of exempt property, is the excess, if any, of the value of the lease on the open market, as determined by the formula contained in the case of De Luz Homes, Inc. v. County of San Diego (1955), 45 Cal. 2d 546, over the present worth of the rentals under said lease for the unexpired term thereof.",
     "A possessory interest taxable under the provisions of this section shall be assessed to the lessee on the same basis or percentage of valuation employed as to other tangible property on the same roll.",
     "This section applies only to possessory interests created prior to the date on which the decision of the California Supreme Court in De Luz Homes, Inc. v. County of San Diego (1955), 45 Cal. 2d 546, became final. It does not, however, apply to any of such interests created prior to that date that thereafter have been, or may hereafter be, extended or renewed, irrespective of whether the renewal or extension is provided for in the instrument creating the interest.",
     "This section does not apply to leasehold estates for the production of gas, petroleum and other hydrocarbon substances from beneath the surface of the earth, and other rights relating to such substances which constitute incorporeal hereditaments or profits a prendre."]
  -- CA:107.2@RTC107.2.19671684
  | .oilBefore =>
    ["The full cash value of leasehold estates in exempt property for the production of gas, petroleum and other hydrocarbon substances from beneath the surface of the earth, and all other taxable rights to produce gas, petroleum and other hydrocarbon substances from exempt property (all of which rights are hereinafter in this section referred to as “such oil and gas interests”), is the value of such oil and gas interests exclusive of the value of any royalties or other rights to share in production from exempt property owned by any tax-exempt entity, whether receivable in money or property and whether measured by or based upon production or income or both.",
     "This section applies to such oil and gas interests created prior to the date on which the decision in De Luz Homes, Inc. v. County of San Diego (1955) 45 Cal. 2d 546, became final. This section does not, however, apply to any of such oil and gas interests created prior to such date which have been after such date or are hereafter extended or renewed, unless such extension or renewal is pursuant to authority in a contract, lease, statute, regulation, city charter, ordinance, or other source, which authority permits no reduction of the rate of royalty or other right to share in production on grounds of an increase in the assessed valuation of such oil and gas interest. Moreover, this section does not apply to any of such oil and gas interests if the rate of royalties or other right to share in production has, prior to the effective date of this section, been reduced to adjust for the fact that certain assessors have valued such oil and gas interests without excluding the value of said royalties or other rights to share in production."]
  -- CA:107.3@RTC107.3.19671684
  | .oilLater =>
    ["The full cash value of leasehold estates in exempt property for the production of gas, petroleum and other hydrocarbon substances from beneath the surface of the earth and all other taxable rights to produce gas, petroleum and other hydrocarbon substances from exempt property (all of which rights are hereinafter in this section referred to as “such oil and gas interests”), is the value of such oil and gas interests, exclusive of the value of any royalties or other rights to share in production from exempt property owned by any tax-exempt entity, whether receivable in money or property and whether measured by or based upon production or income or both.",
     "This section applies to:",
     "(a) Such oil and gas interests created prior to the date on which the decision in De Luz Homes, Inc. v. County of San Diego (1955) 45 Cal. 2d 546, became final to which Section 107.2 of this code does not apply because said interests were extended or renewed on or before July 26, 1963.",
     "(b) Such oil and gas interests created on or after the date on which said decision become final and on or before July 26, 1963.",
     "This section does not, however, apply to any of such oil and gas interests extended or renewed after July 26, 1963, unless such extension or renewal is pursuant to authority in a contract, lease, statute, regulation, city charter, ordinance or other source which authority permits no reduction of the rate of royalty or other right to share in production upon the ground of an increase in the assessed valuation of such oil and gas interest. Moreover, this section does not apply to any of such oil and gas interests if the rate of royalties or other right to share in production has, prior to the effective date of this section, been reduced to adjust for the fact that certain assessors have valued such oil and gas interests without excluding the value of said royalties or other rights to share in production."]
  -- CA:107.7@RTC107.7.2008179197
  | .videoAccess =>
    ["(a) When valuing possessory interests in real property created by the right to place wires, conduits, and appurtenances along or across public streets, rights-of-way, or public easements contained in either a cable franchise or license granted pursuant to Section 53066 of the Government Code (a “cable possessory interest”) or a state franchise to provide video service pursuant to Section 5840 of the Public Utilities Code (a “video possessory interest”), the assessor shall value these possessory interests consistent with the requirements of Section 401. The methods of valuation shall include, but not be limited to, the comparable sales method, the income method (including, but not limited to, capitalizing rent), or the cost method.",
     "(b) (1) The preferred method of valuation of a cable television possessory interest or video service possessory interest by the assessor is capitalizing the annual rent, using an appropriate capitalization rate.",
     "(2) For purposes of this section, the annual rent shall be that portion of that franchise fee received that is determined to be payment for the cable possessory interest or video service possessory interest for the actual remaining term or the reasonably anticipated term of the franchise or license or the appropriate economic rent. If the assessor does not use a portion of the franchise fee as the economic rent, the resulting assessments shall not benefit from any presumption of correctness.",
     "(c) If the comparable sales method, which is not the preferred method, is used by the assessor to value a cable possessory interest or video service possessory interest when sold in combination with other property, including, but not limited to, intangible assets or rights, the resulting assessments shall not benefit from any presumption of correctness.",
     "(d) Intangible assets or rights of a cable system or the provider of video services are not subject to ad valorem property taxation. These intangible assets or rights include, but are not limited to: franchises or licenses to construct, operate, and maintain a cable system or video service system for a specified franchise term (excepting therefrom that portion of the franchise or license which grants the possessory interest); subscribers, marketing, and programming contracts; nonreal property lease agreements; management and operating systems; a workforce in place; going concern value; deferred, startup, or prematurity costs; covenants not to compete; and goodwill. However, a cable possessory interest or video service possessory interest may be assessed and valued by assuming the presence of intangible assets or rights necessary to put the cable possessory interest or video service possessory interest to beneficial or productive use in an operating cable system or video service system.",
     "(e) If a change in ownership of a cable possessory interest or video service possessory interest occurs, the person or legal entity required to file a statement pursuant to Section 480, 480.1, or 480.2 shall, at the request of the assessor, provide as a part of that statement the following, if applicable: confirmation of the sales price, allocation of the sales price among the counties, and gross revenue and franchise fee expenses of the cable system or video service system by county. Failure to provide the statement information shall result in a penalty as provided in Section 482, except that the maximum penalty shall be five thousand dollars ($5,000)."]
  -- CA:107.9@RTC107.9.1998851
  | .airportTermCap =>
    ["(a) In addition to any taxable real property interests that an operator of certificated aircraft has at a publicly owned airport that are interests stated in a written agreement for terminal, cargo, hangar, automobile parking lot, storage and maintenance facilities and other buildings and the land thereunder leased in whole or in part by an airline (hereafter the “excluded possessory interests”), there exists an additional taxable possessory interest conferred upon an operator of certificated aircraft at a publicly owned airport.",
     "(b) Notwithstanding any other provision of law relating to valuation, for assessments for the 1998–99 fiscal year, and each fiscal year thereafter, (1) regular assessments of all taxable real property interests of the operator of certificated aircraft at a publicly owned airport, other than the excluded possessory interests, and (2) timely escape assessments upon the real property interests governed by this section issued on or after April 1, 1998, pursuant to Sections 531 and 531.2, shall be presumed to be valued and assessed at full cash value for these interests only if the assessor uses the following direct income approach in capitalizing net economic rent:",
     "(1) The economic rent shall be computed by using one-half of the landing fee rate used to calculate the 1996–97 assessment for real property interests, other than excluded possessory interests, multiplied by the aggregate weight of landings by the operator for the airport’s fiscal year prior to the 1996 lien date. The one-half of the landing fee rate used to compute the 1996–97 economic rent shall be annually adjusted in accordance with the percentage change, rounded to the nearest one-thousandth of 1 percent, from October of the prior fiscal year to October of the current fiscal year in the California Consumer Price Index for all items, as determined by the California Department of Industrial Relations, except that in no instance shall this adjusted rate exceed one-half of the airport’s actual landing fee rate for the last full fiscal year. The economic rent shall also be adjusted in proportion to the increase or decrease in the aggregate weight of landings by the operator for the last full fiscal year at each airport in the taxing county. In the case of a new operator, the economic rent shall be determined by reference to a similarly situated operator.",
     "(2) The expense ratio shall be the ratio used by each county for the 1996 lien date.",
     "(3) The capitalization rates shall not exceed, or be less than, the rates used by each county for the 1996 lien date, except that they shall be annually adjusted in proportion to the changes in the “Going-in Cap Rate; All Types” as published by the Real Estate Research Corporation, and, as so adjusted, shall be rounded to the nearest one-half percent. If this information ceases to be published by the Real Estate Research Corporation or the format significantly changes, a publication or adjustment agreed to by the airlines and the taxing counties shall be substituted.",
     "(4) The term of possession for each operator shall be the term used by each county to calculate the 1996–97 assessment, but shall not exceed a maximum term of 20 years. Subject to paragraphs (1) to (3), inclusive, of subdivision (b) of Section 61 as applied to interests subject to this subdivision, changes of ownership and term of possessions shall be determined as follows:",
     "(A) In the case of the creation, renewal, extension or assignment of an operating agreement or permit, without the concurrent creation, renewal, extension or assignment of a terminal, hangar, or cargo facility agreement, no change in ownership will be presumed to have occurred and the term of possession shall be the term used by each county for their 1996–97 assessments, not to exceed a maximum of 20 years.",
     "(B) In the case of the creation, renewal, extension or assignment of a terminal, hangar, or cargo facility agreement, a change in ownership will be presumed to have occurred and the term of possession shall be the actual term stated in the written terminal, hangar, or cargo facility agreement, provided that the term shall not be less than 10 years or exceed 15 years.",
     "(C) In the case of any operator without a terminal, hangar, or cargo facility agreement, the actual creation, renewal, extension or assignment of a written operating agreement or permit shall constitute a change in ownership and the actual term of the operating agreement for that carrier will be used, provided that the term shall not be less than 5 years or exceed more than 15 years.",
     "(5) Nothing in this subdivision is intended to apply to the determination of a term of possession for a possessory interest in an excluded possessory interest.",
     "(c) Notwithstanding subdivision (b), in a county in which 1995–96 landing fees were not used to calculate the 1996–97 assessment, the county shall benefit from the presumption of correctness set forth in subdivision (b) only if the assessor uses the following direct income approach in capitalizing net economic rent:",
     "(1) The calculations required in subdivision (b) are performed using the assessment that would have been derived in the 1996–97 fiscal year had the assessor followed the methodology set forth in subdivision (b) using actual airport data for the 1995–96 fiscal year.",
     "(2) If any portion of the airport’s landing fee rate for the 1995–96 fiscal year was in dispute and resulted in the creation of an escrow account for a portion of the landing fees paid, that portion of the landing fee rate attributable to the escrowed funds shall not be included in the calculations performed in paragraph (1). However, if the dispute is resolved, in whole or in part, in favor of the publicly owned airport and all or a portion of the escrowed funds are released to the airport, the assessor shall, without regard to any other statutorily imposed time limitation, be entitled to recalculate the assessments required by this subdivision using an adjusted landing fee rate that reflects a final decision on the disposition of escrowed funds to produce escape assessments for all affected years.",
     "(d) Value shall be determined as follows:",
     "(1) Economic rent shall be calculated by applying the expense ratio described in paragraph (2) of subdivision (b) to reduce gross income determined pursuant to paragraph (1) of subdivision (b) or (c) and paragraph (2) of subdivision (c) to arrive at an amount that shall be deemed to be equivalent to economic rent.",
     "(2) Economic rent, as so determined, shall be capitalized for the term provided for in paragraph (4) of subdivision (b) at the capitalization rate determined in accordance with paragraph (3) of subdivision (b).",
     "(e) Assessments under this section shall not exceed the factored base year value established under Article XIIIA of the California Constitution. However, adjustments made in aggregate landing weights under this section are deemed to be a valid basis for adjusting the base year value to the extent of the percentage change in landed weights for purposes of Article XIIIA of the California Constitution. Pursuant to Section 65.1, adjustments in aggregate landing weights shall not be considered a change in ownership or a basis for applying a new term of possession in the airlines’ preexisting real property interest."]
  -- CA:155@RTC155.20034718
  | .boardActs =>
    ["The time fixed in this division for the performance of any act by the assessor or county board may be extended by the board or its executive director for not more than 30 days, or, in case of public calamity, 40 days. If an extension of time is granted, the executive director of the board shall give written notice thereof to the county auditor, county tax collector, and the officer or county board to whom the extension is granted. The executive director shall inform the board at its next regular meeting of any action with respect to extensions taken by him or her. There shall be the same extension of time for any act of the board dependent on the act for which time was extended."]
  -- CA:155.3@RTC155.3.19804116
  | .controllerActs =>
    ["The time fixed for the performance of any act by the auditor or tax collector may be extended by the Controller for not more than 30 days, or, in the case of public calamity, 40 days. If an extension of time is granted, the Controller shall give written notice thereof to the county auditor, tax collector, assessor, and board of supervisors. There shall be the same extension of time for any act of the Controller dependent on the act for which time was extended."]
  -- CA:155.20@RTC155.20.20244981
  | .countyMinimal =>
    ["(a) Subject to the limitations listed in subdivisions (b), (c), (d), and (e), a county board of supervisors may exempt from property tax all real property with a base year value (as determined pursuant to Chapter 1 (commencing with Section 50) of Part 0.5) as adjusted by an annual inflation factor pursuant to subdivision (f) of Section 110.1, and personal property with a full value so low that, if not exempt, the total taxes, special assessments, and applicable subventions on the property would amount to less than the cost of assessing and collecting them.",
     "(b) (1) (A) The board of supervisors shall have no authority to exempt property with a total base year value, as adjusted by an annual inflation factor pursuant to subdivision (f) of Section 110.1, or full value of more than ten thousand dollars ($10,000), except as otherwise provided in subparagraph (B).",
     "(B) The limitation specified in subparagraph (A) on the amount of the exemption authorized by this section shall be increased as follows:",
     "(i) For lien dates occurring on or after January 1, 2020, and before January 1, 2030, the limitation is increased to fifty thousand dollars ($50,000) in the case of a possessory interest.",
     "(ii) For lien dates occurring on or after January 1, 2030, the limitation is increased to fifty thousand dollars ($50,000) in the case of a possessory interest, for a temporary and transitory use, in a publicly owned fairground, fairground facility, convention facility, or cultural facility. For purposes of this paragraph, “publicly owned convention or cultural facility” means a publicly owned convention center, civic auditorium, theater, assembly hall, museum, or other civic building that is used primarily for staging any of the following:",
     "(I) Conventions, trade and consumer shows, or civic and community events.",
     "(II) Live theater, dance, or musical productions.",
     "(III) Artistic, historic, technological, or educational exhibits.",
     "(2) In determining the level of the exemption, the board of supervisors shall determine at what level of exemption the costs of assessing the property and collecting taxes, assessments, and subventions on the property exceeds the proceeds to be collected. The board of supervisors shall establish the exemption level uniformly for different classes of property. In making this determination, the board of supervisors may consider the total taxes, special assessments, and applicable subventions for the year of assessment only or for the year of assessment and succeeding years where cumulative revenues will not exceed the cost of assessments and collections.",
     "(3) In administering the exemption authorized by this section, the assessor may opt either to not enroll the property on the assessment roll or to enroll the property and apply the exemption.",
     "(c) This section does not apply to those real or personal properties enumerated in Section 52.",
     "(d) The exemption authorized by this section shall be adopted by the board of supervisors on or before the lien date for the fiscal year to which the exemption is to apply and may, at the option of the board of supervisors, continue in effect for succeeding fiscal years. Any revision or rescission of the exemption shall be adopted by the board of supervisors on or before the lien date for the fiscal year to which that revision or rescission is to apply.",
     "(e) Nothing in this section shall authorize a county board of supervisors to exempt new construction, unless the new total base year value, as adjusted by an annual inflation factor pursuant to subdivision (f) of Section 110.1, of the property, including this new construction, is ten thousand dollars ($10,000) or less."]
  -- CA:166@RTC166.1970748
  | .postmarkWithin =>
    ["(a) Whenever a taxpayer is required to file any statement, affidavit, application, or any other paper or document with a taxing agency by a specified time on a specified date, such filing shall be deemed to be within the specified period if it is sent by United States mail, properly addressed with postage prepaid, and bears a post office cancellation mark of the specified date, or earlier within the specified period, stamped on the envelope, or on itself, or if proof satisfactory to the agency establishes that the mailing occurred on the specified date, or earlier within the specified period.",
     "(b) The provisions of this section shall supersede any contrary special provision of this division unless such special provision specifically provides that this section shall not be applicable.",
     "(c) The provisions of this section are applicable to any filing required to be made by ordinance, rule, or regulation of a taxing agency.",
     "(d) Any statement or affidavit made by a taxpayer asserting such a timely filing must be made within one year of the deadline applicable to the original filing; provided, however, that this subsection shall not apply to any statement or affidavit asserting the timely filing of a property statement or to any statement made by the taxpayer in connection with an escape assessment imposed pursuant to Section 531.",
     "(e) It is the intent of the Legislature that this section be liberally construed in favor of the taxpayer and be applicable to all filings relating to property taxation which are required to be made by a taxpayer by a specified time on a specified date."]
  -- CA:167@RTC167.20112201
  | .burdenOnProof =>
    ["(a) Notwithstanding any other provision of law to the contrary, and except as provided in subdivision (b), there shall be a rebuttable presumption affecting the burden of proof in favor of the taxpayer or assessee who has supplied all information as required by law to the assessor in any administrative hearing involving the imposition of a tax on an owner-occupied single-family dwelling, the assessment of an owner-occupied single-family dwelling pursuant to this division, or the appeal of an escape assessment.",
     "(b) Notwithstanding subdivision (a), the rebuttable presumption described in that subdivision shall not apply in the case of an administrative hearing with respect to the appeal of an escape assessment resulting from a taxpayer’s failure either to file with the assessor a change in ownership statement or a business property statement, or to obtain a permit for new construction.",
     "(c) For the purposes of this section, an owner-occupied single-family dwelling means a single-family dwelling that satisfies both of the following:",
     "(1) The dwelling is the owner’s principal place of residence.",
     "(2) The dwelling qualifies for a homeowners’ property tax exemption."]
  -- CA:168@RTC168.19824311
  | .collectorFacsimile =>
    ["Any document required in this division to be executed by the tax collector may be executed with a facsimile signature in lieu of a manual signature if the manual signature is filed with the Secretary of State and is certified under oath by the tax collector.",
     "Upon compliance with this section, the facsimile signature shall have the same legal effect as the manual signature of the tax collector."]
  -- CA:168.1@RTC168.1.20242171
  | .digitalBOE =>
    ["(a) Notwithstanding subdivision (b) of Section 16.5 of the Government Code, if a county assessor authorizes the submission of a State Board of Equalization form by the use of electronic media pursuant to subdivision (k) of Section 441, a taxpayer may execute that form by electronic signature in lieu of a manual, facsimile, or other signature if both of the following requirements are met:",
     "(1) The electronic signature is accompanied by a form in the signature block that states that the taxpayer certifies or declares under penalty of perjury that all the information, including accompanying statements or materials, in the document is true, correct, and complete to the best of the taxpayer’s knowledge.",
     "(2) The electronic signature is authenticated in a manner that is approved by the State Board of Equalization.",
     "(b) If a county assessor authorizes the submission of a State Board of Equalization form by the use of electronic media and a taxpayer chooses to execute that form by the use of electronic signature pursuant to subdivision (a), a county assessor shall accept the electronic signature pursuant to this section. The county assessor may require payment of a fee in an amount equal to the reasonable costs associated with accepting an electronic signature.",
     "(c) Every county shall adopt any necessary ordinances, resolutions, or other procedures to give effect to this section.",
     "(d) Upon compliance with this section, the electronic signature shall have the same legal effect as the manual, facsimile, or other signature of the taxpayer.",
     "(e) For purposes of this section, “electronic signature” has the same meaning as that term is defined in subdivision (h) of Section 1633.2 of the Civil Code."]
  -- CA:168.5@RTC168.5.19999418
  | .alternateClerk =>
    ["Any document required in this division to be acknowledged by the county clerk at no charge may be acknowledged by a notary public or other county official pursuant to Section 1181 of the Civil Code, at no charge."]
  -- CA:156@RTC156.1967609
  | .abbreviate =>
    ["In the assessment, advertisement, and sale of real property for taxes, initial letters, abbreviations, and figures may be used to designate the township, range, section, or part of a section. Any other abbreviations approved by the board may be used if an explanation of them appears on each page of the roll or a reference appears on each page to a list of abbreviations within each volume of the roll, or if the procedure in Section 109.6 is adopted the list of abbreviations used shall be available to the public in the office of the tax collector. Such list of abbreviations shall be furnished to the tax collector by the assessor."]
  -- CA:158@RTC158.1939154
  | .saleAuthority =>
    ["The Controller has general supervision over the general procedure for tax sales, tax deeds, and redemptions and, to this end, may make any rules and regulations he deems advisable. All county officials are bound by these rules and regulations of the Controller."]
  -- CA:160@RTC160.198614207
  | .titleCollector =>
    ["In any action against the county to quiet title allowed under this division, service of process shall be made on the tax collector of the county where the real property is situated."]
  -- CA:162@RTC162.20112071
  | .photoFee =>
    ["The assessor, tax collector, and auditor shall, except where specifically prohibited by law, charge and collect a fee of one dollar ($1) for preparing each of the following documents:",
     "(a) A certified copy of a redemption certificate.",
     "(b) A certified copy of an installment redemption receipt.",
     "(c) A certified copy of an assessment as entered on the assessment roll.",
     "The fee for providing a copy of a record or document by photographic process shall be the actual cost thereof plus the sum of one dollar ($1). The fee shall be placed in the county general fund."]
  -- CA:162.1@RTC162.1.20112072
  | .paidCertificate =>
    ["(a) The assessor, tax collector, or auditor shall charge and collect a fee to cover the actual and reasonable costs incurred by the assessor, tax collector, or auditor to prepare a certificate of payment showing taxes paid.",
     "(b) The amount of the fee shall be established by the board of supervisors of the county and shall be subject to the requirements of Chapter 12.5 (commencing with Section 54985) of Part 1 of Division 2 of Title 5 of the Government Code."]
  -- CA:162.5@RTC162.5.1957155
  | .taxAgencyRecording =>
    ["Any taxing agency, including a taxing agency having its own system for the levying and collection of taxes or assessments, but excluding a county, may by ordinance or resolution of its governing body provide that the county recorder shall file, record, index, and make notations upon, written instruments pertaining to the assessment, sale, and deeding (whether to such agency or a purchaser therefrom) of property taxed or assessed by such agency in the same manner and with the same effect as provided in this division with respect to comparable instruments pertaining to property subject to county taxes, and the county recorder shall comply with such ordinance or resolution upon payment of the same fees as if the taxing agency were the county. The recorded duplicate of any deed to a taxing agency other than the State or county shall be forwarded by the county recorder to the officer designated in the ordinance or resolution."]
  -- CA:163@RTC163.19955274
  | .bondLienReport =>
    ["Any entity that receives revenue that is derived from payments with respect to an assessment lien created pursuant to the Improvement Bond Act of 1911 (Division 7 (commencing with Section 5000) of the Streets and Highways Code), the Municipal Improvement Act of 1913 (Division 12 (commencing with Section 10000) of the Streets and Highways Code), or the Improvement Bond Act of 1915 (Division 10 (commencing with Section 8500) of the Streets and Highways Code) shall annually notify the assessor of all of the following:",
     "(a) The lien amount on each subject parcel at the time the lien was created.",
     "(b) In the case in which a lien has been completely satisfied, the date and amount of the payment in satisfaction of the lien, and the identity of the party that made that payment.",
     "(c) The amount of the principal balance of the lien on each subject parcel."]
  -- CA:163.5@RTC163.5.1957155
  | .noncountyTitle =>
    ["The provisions of this division relating to actions and proceedings for quieting title to property, and holding any tax deed to be void, shall apply to property assessed, sold, or deeded for the taxes or assessments of any taxing agency, including a taxing agency having its own system for the levying and collection of taxes or assessments, but excluding a county, the same, or as nearly the same as possible, as such provisions apply to property assessed, sold, or deeded for county taxes. For this purpose when used in such provisions:",
     "(a) “State” or “county” means the taxing agency.",
     "(b) “Controller” means the governing body of the taxing agency.",
     "(c) “District attorney” means the attorney or legal counsel of the taxing agency.",
     "Any reference in such provisions to all or any portion of this division shall be deemed for the purposes of this section to refer to comparable provisions of the law, charter, or ordinance pursuant to which the taxing agency involved levies and collects taxes or assessments on property."]
  -- CA:164@RTC164.19571565
  | .sharedAudit =>
    ["The chief accounting officer of each taxing agency other than the State, may examine and audit the accounts of any other taxing agency, other than the State, charged under any provision of this code with the apportionment of the proceeds of collections made on behalf of both agencies. In the event more than one taxing agency has an interest in such collections the governing bodies of the interested taxing agencies may enter into an agreement to accept the report on the audit of the chief accounting officer of one of such interested taxing agencies.",
     "As used in this section, “chief accounting officer” means as to a county the auditor thereof, as to a city the auditor thereof, as to an irrigation district the secretary of the board of directors thereof, and as to any other taxing agency the officer designated as its chief accounting officer by the governing body thereof."]
  -- CA:169@RTC169.19933871
  | .uniformAppraisal =>
    ["The board shall encourage uniform statewide appraisal and assessment practices."]
  -- CA:181@RTC181.200277511
  | .stormCounty =>
    ["As used in this chapter:",
     "(a) “Eligible county” means a county which meets both of the following requirements:",
     "(1) Has been proclaimed by the Governor to be in a state of disaster as a result of storms and floods occurring during February 1986.",
     "(2) Has adopted an ordinance providing for property reassessment pursuant to Section 170.",
     "(b) “Eligible property” means real property and any manufactured home which has received the homeowners’ exemption or is eligible for the homeowners’ exemption as of March 1, 1986, and which is located in an eligible county.",
     "(c) “Property tax deferral claim” means a claim filed by the owner of eligible property in conjunction with or in addition to the filing of an application for reassessment of that property pursuant to Section 170, which enables the owner to defer payment of the April 10, 1986, installment of taxes on property on the regular secured roll for the 1985–86 fiscal year, as provided in Section 185."]
  -- CA:185@RTC185.198611104
  | .stormSecond =>
    ["(a) Any owner of eligible property who files on or before April 10, 1986, a claim for reassessment pursuant to the provisions of Section 170 based upon flood or storm damage occurring in February 1986 and amounting to ten thousand dollars ($10,000) or more under procedures set forth in subdivision (b) of Section 170, may apply to the county assessor to defer payment of the second installment of property taxes on the regular secured roll for the 1985–86 fiscal year with respect to that property which are due no later than April 10, 1986. If a timely claim is filed, the payment shall be deferred without penalty or interest until the assessor has reassessed the property and a corrected bill prepared pursuant to the provisions of Section 170 has been issued to the property owner. Taxes deferred pursuant to this section are due 30 days after the date the corrected tax bill is issued and if unpaid thereafter are delinquent as provided in Section 2610.5 and shall be subject to the penalty provided by law.",
     "(b) If, following reassessment pursuant to subdivision (a), the assessor determines that an owner who applied and was granted a deferral of property taxes did not file a claim in good faith, the owner shall be assessed a delinquency penalty for the nonpayment of the deferred taxes.",
     "(c) The provisions of this section do not apply to property taxes paid through impound accounts."]
  -- CA:197@RTC197.200277513
  | .quakeProperty =>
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
  | .quakeFirst =>
    ["(a) Any owner of eligible property who files on or before December 10, 1989, a claim for reassessment pursuant to Section 170 may apply to the county assessor to defer payment of the first installment of property taxes on the regular secured roll for the 1989–90 fiscal year with respect to that property which are due no later than December 10, 1989. If a timely claim is filed, the payment shall be deferred without penalty or interest until the assessor has reassessed the property and a corrected bill prepared pursuant to the provisions of Section 170 has been sent to the property owner. Taxes deferred pursuant to this section are due 30 days after receipt by the owner of the corrected tax bill and if unpaid thereafter are delinquent as provided in Section 2610.5 and shall be subject to the penalty provided by law.",
     "(b) If, following reassessment pursuant to subdivision (a), the assessor determines that an owner who applied and was granted a deferral of property taxes did not file the claim in good faith, the owner shall be assessed a delinquency penalty for the nonpayment of the deferred taxes.",
     "(c) The provisions of this section do not apply to property taxes paid through impound accounts."]
  -- CA:197.9@RTC197.9.19891611
  | .quakeSupplement =>
    ["Each eligible county may adopt an ordinance to permit the deferral of unpaid nondelinquent 1989–90 fiscal year supplemental roll taxes on eligible property reassessed pursuant to Chapter 3.5 (commencing with Section 75) of Part 0. 5 if the owner files a claim for deferral on or before December 10, 1989, with the assessor. Taxes deferred pursuant to this section shall be due on the last day of the month following the month in which the corrected bill is mailed or the delinquent date of the first installment of the original bill, whichever is later."]
  -- CA:198.1@RTC198.1.19891612
  | .temporaryPause =>
    ["Any eligible county may adopt an ordinance providing for the temporary postponement of the April 10, 1990, installment of taxes on property on the regular secured roll for the 1989–90 fiscal year until December 10, 1990, and, notwithstanding any other provision of this chapter, the further postponement of the December 10, 1989, installment of taxes on property on the regular secured roll for the 1988–89 fiscal year until December 10, 1990. The state shall provide no reimbursement payments to local jurisdictions for the postponement of property taxes pursuant to this section."]
  -- CA:182@RTC182.198611103
  | .oldDelinquent =>
    ["On or before May 31, 1986, the tax collector of an eligible county shall certify to the Director of Finance the total amount of the second installment of property taxes on the regular secured roll for the 1985–86 fiscal year which are not paid by 5 p.m. on April 10, 1986, and which are delinquent, less the total amount of payments of that second installment received between April 10, 1986, and the date of the tax collector’s certification, and the delinquency percentage rate for property taxes on the regular secured roll for the 1982–83, 1983–84, and 1984–85 fiscal years."]
  -- CA:182.5@RTC182.5.1986163
  | .reportSupplement86 =>
    ["If an eligible county has adopted an ordinance in accordance with Section 191, the tax collector shall certify to the Director of Finance on or before May 1, 1986, the total amount of supplemental roll property tax deferral claims submitted pursuant to Section 191 to the county by 5 p.m. on April 10, 1986."]
  -- CA:183@RTC183.1986163
  | .averageDelinquency =>
    ["If the tax collector of an eligible county has certified to the Director of Finance the information specified in Section 182, the Director of Finance shall determine an amount for payment to the county which is equal to the amount of the second installment of property taxes on the regular secured roll for the 1985–86 fiscal year which is not paid by 5 p.m. on April 10, 1986, less a percentage of that amount which is equal to the average delinquency rate for property taxes on the regular secured roll for the immediately preceding three fiscal years. The Director of Finance shall certify the amount so determined to the Controller for allocation to the county. Upon receipt of certification by the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:184@RTC184.1986163
  | .certifiedAmount86 =>
    ["If the tax collector of an eligible county has certified to the Director of Finance the information specified in Section 182.5, the Director of Finance shall certify this amount to the Controller for allocation to the county. Upon receipt of certification by the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:187@RTC187.1986163
  | .stormRemit =>
    ["On or before December 31, 1986, each eligible county shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 183, less the amount of its property tax revenue lost in the 1985–86 fiscal year as a result of the reassessment pursuant to Section 170 of that property which was damaged or destroyed by the storms and floods of February 1986. If the amount computed pursuant to this section for an eligible county is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:187.5@RTC187.5.1986163
  | .stormExtra =>
    ["On or before December 31, 1986, each eligible county which has adopted an ordinance in accordance with Section 191, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 184, less the amount of its supplemental roll property tax revenue lost in the 1985–86 fiscal year as the result of reassessment pursuant to Section 170 of that property which was damaged or destroyed by the storms and floods of February 1986 and for which a deferral of supplemental roll property taxes was claimed pursuant to the ordinance adopted in accordance with Section 191."]
  -- CA:188@RTC188.198611105
  | .stormAudit =>
    ["The allocation of funds to and the repayment of funds by counties made pursuant to this chapter shall be subject to review and audit by the Controller."]
  -- CA:188.5@RTC188.5.1986163
  | .stormReview =>
    ["The Department of Finance and the Controller shall establish guidelines in carrying out the provisions of this chapter. These guidelines shall include a procedure for the review of claims submitted by an eligible county to the Department of Finance for allocations under this chapter. Notwithstanding Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code, these standards shall not be subject to the review and approval of the Office of Administrative Law."]
  -- CA:189@RTC189.1986163
  | .notifyOwners =>
    ["Each eligible county shall make every reasonable effort to inform eligible property owners of the benefits provided by this chapter."]
  -- CA:197.2@RTC197.2.1989167
  | .reportFirst89 =>
    ["On or before January 15, 1990, the tax collector of an eligible county shall certify to the Director of Finance the total amount of the first installment of property taxes for all eligible property on both the regular secured roll and the supplemental roll for the 1989–90 fiscal year which were deferred pursuant to Section 197.1."]
  -- CA:197.3@RTC197.3.1989168
  | .reportSupplement89 =>
    ["If an eligible county has adopted an ordinance in accordance with Section 197.9, the tax collector shall certify to the Director of Finance on or before January 31, 1990, the total amount of supplemental roll property tax deferral claims submitted pursuant to Section 197.9 to the county by 5 p.m. on December 10, 1989."]
  -- CA:197.4@RTC197.4.198761
  | .certifiedAmount89 =>
    ["After the tax collector of an eligible county has made the applicable certification to the Director of Finance pursuant to Section 197.2, the director shall, within 30 days and after verification, certify this amount to the Controller for allocation to the county. Upon receipt of certification by the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:197.5@RTC197.5.1989169
  | .quakeRemit =>
    ["On or before December 31, 1990, each eligible county shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 197.4, less the amount of its property tax revenue lost in the 1989–90 fiscal year with respect to eligible properties as a result of the reassessment pursuant to Section 170 of that property. If the amount computed pursuant to this section for an eligible county is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:197.6@RTC197.6.19891610
  | .quakeExtra =>
    ["On or before December 31, 1990, each eligible county which has adopted an ordinance in accordance with Section 197.9, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 197.4, less the amount of its supplemental roll property tax revenue lost in the 1989–90 fiscal year with respect to eligible properties as the result of reassessment pursuant to Section 170 of that property. If the amount computed pursuant to this section for an eligible county is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:197.8@RTC197.8.198761
  | .quakeAudit =>
    ["The allocation of funds to, and the repayment of funds by, counties made pursuant to this chapter shall be subject to review and audit by the Controller."]
  -- CA:198@RTC198.198761
  | .quakeReview =>
    ["The Department of Finance shall establish guidelines in carrying out this chapter. These guidelines shall include a procedure for the review of claims submitted by an eligible county to the Department of Finance. Notwithstanding Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code, these standards shall not be subject to the review and approval of the Office of Administrative Law."]
  -- US:872
  | .usOrConnected =>
    ["In the case of a nonresident alien individual, except where the context clearly indicates otherwise, gross income includes only—",
     "gross income which is derived from sources within the United States and which is not effectively connected with the conduct of a trade or business within the United States, and",
     "gross income which is effectively connected with the conduct of a trade or business within the United States.",
     "The following items shall not be included in gross income of a nonresident alien individual, and shall be exempt from taxation under this subtitle:",
     "Gross income derived by an individual resident of a foreign country from the international operation of a ship or ships if such foreign country grants an equivalent exemption to individual residents of the United States.",
     "Gross income derived by an individual resident of a foreign country from the international operation of aircraft if such foreign country grants an equivalent exemption to individual residents of the United States.",
     "Compensation paid by a foreign employer to a nonresident alien individual for the period he is temporarily present in the United States as a nonimmigrant under subparagraph (F), (J), or (Q) of section 101(a)(15) of the Immigration and Nationality Act, as amended. For purposes of this paragraph, the term “foreign employer” means—",
     "a nonresident alien individual, foreign partnership, or foreign corporation, or",
     "an office or place of business maintained in a foreign country or in a possession of the United States by a domestic corporation, a domestic partnership, or an individual who is a citizen or resident of the United States.",
     "Income derived by a nonresident alien individual from a series E or series H United States savings bond, if such individual acquired such bond while a resident of the Ryukyu Islands or the Trust Territory of the Pacific Islands.",
     "Gross income derived by a nonresident alien individual from a legal wagering transaction initiated outside the United States in a parimutuel pool with respect to a live horse race or dog race in the United States.",
     "Income to which paragraphs (1) and (2) apply shall include income which is derived from the rental on a full or bareboat basis of a ship or ships or aircraft, as the case may be.",
     "The Secretary may provide that this subsection be applied separately with respect to income from different types of transportation.",
     "To the extent provided in regulations, a possession of the United States shall be treated as a foreign country for purposes of this subsection."]
  -- US:873
  | .eciDeductions =>
    ["In the case of a nonresident alien individual, the deductions shall be allowed only for purposes of section 871(b) and (except as provided by subsection (b)) only if and to the extent that they are connected with income which is effectively connected with the conduct of a trade or business within the United States; and the proper apportionment and allocation of the deductions for this purpose shall be determined as provided in regulations prescribed by the Secretary.",
     "The following deductions shall be allowed whether or not they are connected with income which is effectively connected with the conduct of a trade or business within the United States:",
     "The deduction allowed by section 165 for casualty or theft losses described in paragraph (2) or (3) of section 165(c), but only if the loss is of property located within the United States.",
     "The deduction for charitable contributions and gifts allowed by section 170.",
     "The deduction for personal exemptions allowed by section 151, except that only one exemption shall be allowed under section 151 unless the taxpayer is a resident of a contiguous country or is a national of the United States.",
     "For rule that certain foreign taxes are not to be taken into account in determining deduction or credit, see section 906(b)(1)."]
  -- US:874
  | .nraReturns =>
    ["A nonresident alien individual shall receive the benefit of the deductions and credits allowed to him in this subtitle only by filing or causing to be filed with the Secretary a true and accurate return, in the manner prescribed in subtitle F (sec. 6001 and following, relating to procedure and administration), including therein all the information which the Secretary may deem necessary for the calculation of such deductions and credits. This subsection shall not be construed to deny the credits provided by sections 31 and 33 for tax withheld at source or the credit provided by section 34 for certain uses of gasoline and special fuels.",
     "The benefit of the deduction for exemptions under section 151 may, in the discretion of the Secretary, and under regulations prescribed by the Secretary, be received by a non-resident alien individual entitled thereto, by filing a claim therefor with the withholding agent.",
     "Except as provided in section 906, a nonresident alien individual shall not be allowed the credits against the tax for taxes of foreign countries and possessions of the United States allowed by section 901."]
  -- US:875
  | .deemedTrade =>
    ["For purposes of this subtitle—",
     "a nonresident alien individual or foreign corporation shall be considered as being engaged in a trade or business within the United States if the partnership of which such individual or corporation is a member is so engaged, and",
     "a nonresident alien individual or foreign corporation which is a beneficiary of an estate or trust which is engaged in any trade or business within the United States shall be treated as being engaged in such trade or business within the United States."]
  -- US:31
  | .lastFiscalYear =>
    ["The amount withheld as tax under chapter 24 shall be allowed to the recipient of the income as a credit against the tax imposed by this subtitle.",
     "The amount so withheld during any calendar year shall be allowed as a credit for the taxable year beginning in such calendar year. If more than one taxable year begins in a calendar year, such amount shall be allowed as a credit for the last taxable year so beginning.",
     "The Secretary may prescribe regulations providing for the crediting against the tax imposed by this subtitle of the amount determined by the taxpayer or the Secretary to be allowable under section 6413(c) as a special refund of tax imposed on wages. The amount allowed as a credit under such regulations shall, for purposes of this subtitle, be considered an amount withheld at source as tax under section 3402.",
     "Any amount to which paragraph (1) applies shall be allowed as a credit for the taxable year beginning in the calendar year during which the wages were received. If more than one taxable year begins in the calendar year, such amount shall be allowed as a credit for the last taxable year so beginning.",
     "Any credit allowed by subsection (a) for any amount withheld under section 3406 shall be allowed for the taxable year of the recipient of the income in which the income is received."]
  -- US:34
  | .twoFuelRoutes =>
    ["There shall be allowed as a credit against the tax imposed by this subtitle for the taxable year an amount equal to the sum of the amounts payable to the taxpayer—",
     "under section 6420 (determined without regard to section 6420(g)),",
     "under section 6421 (determined without regard to section 6421(i)), and",
     "under section 6427 (determined without regard to section 6427(k)).",
     "Credit shall not be allowed under subsection (a) for any amount payable under section 6421 or 6427, if a claim for such amount is timely filed and, under section 6421(i) or 6427(k), is payable under such section."]
  -- US:27
  | .creditForTax =>
    ["The amount of taxes imposed by foreign countries and possessions of the United States shall be allowed as a credit against the tax imposed by this chapter to the extent provided in section 901 1 1 So in original. Probably should be followed by a period."]
  -- US:906
  | .alienForeignCredit =>
    ["A nonresident alien individual or a foreign corporation engaged in trade or business within the United States during the taxable year shall be allowed a credit under section 901 for the amount of any income, war profits, and excess profits taxes paid or accrued during the taxable year to any foreign country or possession of the United States with respect to income effectively connected with the conduct of a trade or business within the United States.",
     "For purposes of subsection (a) and for purposes of determining the deductions allowable under sections 873(a) and 882(c), in determining the amount of any tax paid or accrued to any foreign country or possession there shall not be taken into account any amount of tax to the extent the tax so paid or accrued is imposed with respect to income from sources within the United States which would not be taxed by such foreign country or possession but for the fact that—",
     "in the case of a nonresident alien individual, such individual is a citizen or resident of such foreign country or possession, or",
     "in the case of a foreign corporation, such corporation was created or organized under the law of such foreign country or possession or is domiciled for tax purposes in such country or possession.",
     "For purposes of subsection (a), in applying section 904 the taxpayer’s taxable income shall be treated as consisting only of the taxable income effectively connected with the taxpayer’s conduct of a trade or business within the United States.",
     "The credit allowed pursuant to subsection (a) shall not be allowed against any tax imposed by section 871(a) (relating to income of nonresident alien individual not connected with United States business) or 881 (relating to income of foreign corporations not connected with United States business).",
     ", (5) Repealed. Pub. L. 115–97, title I, § 14301(c)(23) , Dec. 22, 2017 , 131 Stat. 2223 .]",
     "No credit shall be allowed under this section against the tax imposed by section 884."]
  -- US:1446
  | .partnerPayments =>
    ["If—",
     "a partnership has effectively connected taxable income for any taxable year, and",
     "any portion of such income is allocable under section 704 to a foreign partner,",
     "such partnership shall pay a withholding tax under this section at such time and in such manner as the Secretary shall by regulations prescribe.",
     "The amount of the withholding tax payable by any partnership under subsection (a) shall be equal to the applicable percentage of the effectively connected taxable income of the partnership which is allocable under section 704 to foreign partners.",
     "For purposes of paragraph (1), the term “applicable percentage” means—",
     "the highest rate of tax specified in section 1 in the case of the portion of the effectively connected taxable income which is allocable under section 704 to foreign partners who are not corporations, and",
     "the highest rate of tax specified in section 11(b) in the case of the portion of the effectively connected taxable income which is allocable under section 704 to foreign partners which are corporations.",
     "For purposes of this section, the term “effectively connected taxable income” means the taxable income of the partnership which is effectively connected (or treated as effectively connected) with the conduct of a trade or business in the United States computed with the following adjustments:",
     "Paragraph (1) of section 703(a) shall not apply.",
     "The partnership shall be allowed a deduction for depletion with respect to oil and gas wells but the amount of such deduction shall be determined without regard to sections 613 and 613A.",
     "There shall not be taken into account any item of income, gain, loss, or deduction to the extent allocable under section 704 to any partner who is not a foreign partner.",
     "Each foreign partner of a partnership shall be allowed a credit under section 33 for such partner’s share of the withholding tax paid by the partnership under this section. Such credit shall be allowed for the partner’s taxable year in which (or with which) the partnership taxable year (for which such tax was paid) ends.",
     "Except as provided in regulations, a foreign partner’s share of any withholding tax paid by the partnership under this section shall be treated as distributed to such partner by such partnership on the earlier of—",
     "the day on which such tax was paid by the partnership, or",
     "the last day of the partnership’s taxable year for which such tax was paid.",
     "For purposes of this section, the term “foreign partner” means any partner who is not a United States person.",
     "Except as provided in this subsection, if any portion of the gain (if any) on any disposition of an interest in a partnership would be treated under section 864(c)(8) as effectively connected with the conduct of a trade or business within the United States, the transferee shall be required to deduct and withhold a tax equal to 10 percent of the amount realized on the disposition.",
     "No person shall be required to deduct and withhold any amount under paragraph (1) with respect to any disposition if the transferor furnishes to the transferee an affidavit by the transferor stating, under penalty of perjury, the transferor’s United States taxpayer identification number and that the transferor is not a foreign person.",
     "Subparagraph (A) shall not apply to any disposition if—",
     "the transferee has actual knowledge that the affidavit is false, or the transferee receives a notice (as described in section 1445(d)) from a transferor’s agent or transferee’s agent that such affidavit or statement is false, or",
     "the Secretary by regulations requires the transferee to furnish a copy of such affidavit or statement to the Secretary and the transferee fails to furnish a copy of such affidavit or statement to the Secretary at such time and in such manner as required by such regulations.",
     "The rules of section 1445(d) shall apply to a transferor’s agent or transferee’s agent with respect to any affidavit described in subparagraph (A) in the same manner as such rules apply with respect to the disposition of a United States real property interest under such section.",
     "At the request of the transferor or transferee, the Secretary may prescribe a reduced amount to be withheld under this section if the Secretary determines that to substitute such reduced amount will not jeopardize the collection of the tax imposed under this title with respect to gain treated under section 864(c)(8) as effectively connected with the conduct of a trade or business with in the United States.",
     "If a transferee fails to withhold any amount required to be withheld under paragraph (1), the partnership shall be required to deduct and withhold from distributions to the transferee a tax in an amount equal to the amount the transferee failed to withhold (plus interest under this title on such amount).",
     "Any term used in this subsection which is also used under section 1445 shall have the same meaning as when used in such section.",
     "The Secretary shall prescribe such regulations or other guidance as may be necessary to carry out the purposes of this subsection, including regulations providing for exceptions from the provisions of this subsection.",
     "The Secretary shall prescribe such regulations as may be necessary to carry out the purposes of this section, including—",
     "regulations providing for the application of this section in the case of publicly traded partnerships, and",
     "regulations providing—",
     "that, for purposes of section 6655, the withholding tax imposed under this section shall be treated as a tax imposed by section 11 and any partnership required to pay such tax shall be treated as a corporation, and",
     "appropriate adjustments in applying section 6655 with respect to such withholding tax."]
  -- CA:18666@RTC18666.202623631
  | .foreignPartner =>
    ["(a) Section 1446 of the Internal Revenue Code, relating to withholding of tax on foreign partners’ share of effectively connected income, shall apply to the extent that the amounts represent income from California sources, except as otherwise provided.",
     "(b) (1) The rate of tax referred to in Section 1446(b)(2)(A) of the Internal Revenue Code shall be the maximum tax rate specified in Sections 17041 and 17043, as applicable, rather than the rate specified in Section 1 of the Internal Revenue Code.",
     "(2) The rate of tax referred to in Section 1446(b)(2)(B) of the Internal Revenue Code shall be the rate specified in Section 23151, 23181, or 23183, as applicable, rather than the rate specified in Section 11 of the Internal Revenue Code.",
     "(3) Section 1446(f) of the Internal Revenue Code, relating to special rules for withholding on dispositions of partnership interests, shall not apply."]
  -- US:1441
  | .alienPayee =>
    ["Except as otherwise provided in subsection (c), all persons, in whatever capacity acting (including lessees or mortgagors of real or personal property, fiduciaries, employers, and all officers and employees of the United States) having the control, receipt, custody, disposal, or payment of any of the items of income specified in subsection (b) (to the extent that any of such items constitutes gross income from sources within the United States), of any nonresident alien individual or of any foreign partnership shall (except as otherwise provided in regulations prescribed by the Secretary under section 874) deduct and withhold from such items a tax equal to 30 percent thereof, except that in the case of any item of income specified in the second sentence of subsection (b), the tax shall be equal to 14 percent of such item.",
     "The items of income referred to in subsection (a) are interest (other than original issue discount as defined in section 1273), dividends, rent, salaries, wages, premiums, annuities, compensations, remunerations, emoluments, or other fixed or determinable annual or periodical gains, profits, and income, gains described in section 631(b) or (c), amounts subject to tax under section 871(a)(1)(C), and gains subject to tax under section 871(a)(1)(D). The items of income referred to in subsection (a) from which tax shall be deducted and withheld at the rate of 14 percent are amounts which are received by a nonresident alien individual who is temporarily present in the United States as a nonimmigrant under subparagraph (F), (J), (M), or (Q) of section 101(a)(15) of the Immigration and Nationality Act and which are—",
     "incident to a qualified scholarship to which section 117(a) applies, but only to the extent includible in gross income; or",
     "in the case of an individual who is not a candidate for a degree at an educational organization described in section 170(b)(1)(A)(ii), granted by—",
     "an organization described in section 501(c)(3) which is exempt from tax under section 501(a),",
     "a foreign government,",
     "an international organization, or a binational or multinational educational and cultural foundation or commission created or continued pursuant to the Mutual Educational and Cultural Exchange Act of 1961, or",
     "the United States, or an instrumentality or agency thereof, or a State, or a possession of the United States, or any political subdivision thereof, or the District of Columbia,",
     "as a scholarship or fellowship for study, training, or research in the United States. In the case of a nonresident alien individual who is a member of a domestic partnership, the items of income referred to in subsection (a) shall be treated as referring to items specified in this subsection included in his distributive share of the income of such partnership.",
     "No deduction or withholding under subsection (a) shall be required in the case of any item of income (other than compensation for personal services) which is effectively connected with the conduct of a trade or business within the United States and which is included in the gross income of the recipient under section 871(b)(2) for the taxable year.",
     "The Secretary may authorize the tax under subsection (a) to be deducted and withheld from the interest upon any securities the owners of which are not known to the withholding agent.",
     "The deduction and withholding in the case of interest on bonds, mortgages, or deeds of trust or other similar obligations of a corporation, within subsections (a), (b), and (c) of section 1451 (as in effect before its repeal by the Tax Reform Act of 1984) were it not for the fact that the maturity date of such obligations has been extended on or after January 1, 1934 , and the liability assumed by the debtor exceeds 27½ percent of the interest, shall not exceed the rate of 27½ percent per annum.",
     "Under regulations prescribed by the Secretary, compensation for personal services may be exempted from deduction and withholding under subsection (a).",
     "In the case of gains described in section 631(b) or (c), and gains subject to tax under section 871(a)(1)(D), the amount required to be deducted and withheld shall, if the amount of such gain is not known to the withholding agent, be such amount, not exceeding 30 percent of the amount payable, as may be necessary to assure that the tax deducted and withheld shall not be less than 30 percent of such gain.",
     "No deduction or withholding under subsection (a) shall be required in the case of amounts of per diem for subsistence paid by the United States Government (directly or by contract) to any nonresident alien individual who is engaged in any program of training in the United States under the Mutual Security Act of 1954, as amended.",
     "No deduction or withholding under subsection (a) shall be required in the case of any amount received as an annuity if such amount is, under section 871(f), exempt from the tax imposed by section 871(a).",
     "The Secretary may prescribe such regulations as may be necessary for the deduction and withholding of the tax on original issue discount subject to tax under section 871(a)(1)(C) including rules for the deduction and withholding of the tax on original issue discount from payments of interest.",
     "In the case of portfolio interest (within the meaning of section 871(h)), no tax shall be required to be deducted and withheld from such interest unless the person required to deduct and withhold tax from such interest knows, or has reason to know, that such interest is not portfolio interest by reason of section 871(h)(3) or (4).",
     "No tax shall be required to be deducted and withheld under subsection (a) from any amount described in section 871(i)(2).",
     "No tax shall be required to be deducted and withheld under subsection (a) from any amount exempt from the tax imposed by section 871(a)(1)(A) by reason of section 871(j).",
     "No tax shall be required to be deducted and withheld under subsection (a) from any amount exempt from the tax imposed by section 871(a)(1)(A) by reason of section 871(k).",
     "For purposes of subparagraph (A), clause (i) of section 871(k)(1)(B) shall not apply to any dividend unless the regulated investment company knows that such dividend is a dividend referred to in such clause. A similar rule shall apply with respect to the exception contained in section 871(k)(2)(B).",
     "Subject to such terms and conditions as may be provided by regulations prescribed by the Secretary, subsection (a) shall not apply in the case of a foreign partnership engaged in trade or business within the United States if the Secretary determines that the requirements of subsection (a) impose an undue administrative burden and that the collection of the tax imposed by section 871(a) on the members of such partnership who are nonresident alien individuals will not be jeopardized by the exemption.",
     "For purposes of this section, the term “nonresident alien individual” includes an alien resident of Puerto Rico.",
     "For sources of income derived from, or for services performed with respect to, the exploration or exploitation of natural resources on submarine areas adjacent to the territorial waters of the United States, see section 638.",
     "For provision treating 85 percent of social security benefits as subject to withholding under this section, see section 871(a)(3)."]
  -- US:1442
  | .foreignEntity =>
    ["In the case of foreign corporations subject to taxation under this subtitle, there shall be deducted and withheld at the source in the same manner and on the same items of income as is provided in section 1441 a tax equal to 30 percent thereof. For purposes of the preceding sentence, the references in section 1441(b) to sections 871(a)(1)(C) and (D) shall be treated as referring to sections 881(a)(3) and (4), the reference in section 1441(c)(1) to section 871(b)(2) shall be treated as referring to section 842 or section 882(a)(2), as the case may be, the reference in section 1441(c)(5) to section 871(a)(1)(D) shall be treated as referring to section 881(a)(4), the reference in section 1441(c)(8) to section 871(a)(1)(C) shall be treated as referring to section 881(a)(3), the references in section 1441(c)(9) to sections 871(h) and 871(h)(3) or (4) shall be treated as referring to sections 881(c) and 881(c)(3) or (4), the reference in section 1441(c)(10) to section 871(i)(2) shall be treated as referring to section 881(d), and the references in section 1441(c)(12) to sections 871(a) and 871(k) shall be treated as referring to sections 881(a) and 881(e) (except that for purposes of applying subparagraph (A) of section 1441(c)(12), as so modified, clause (ii) of section 881(e)(1)(B) shall not apply to any dividend unless the regulated investment company knows that such dividend is a dividend referred to in such clause).",
     "Subject to such terms and conditions as may be provided by regulations prescribed by the Secretary, subsection (a) shall not apply in the case of a foreign corporation engaged in trade or business within the United States if the Secretary determines that the requirements of subsection (a) impose an undue administrative burden and that the collection of the tax imposed by section 881 on such corporation will not be jeopardized by the exemption.",
     "For purposes of this section, the term “foreign corporation” does not include a corporation created or organized in Guam, American Samoa, the Northern Mariana Islands, or the Virgin Islands or under the law of any such possession if the requirements of subparagraphs (A), (B), and (C) of section 881(b)(1) are met with respect to such corporation.",
     "If dividends are received during a taxable year by a corporation—",
     "created or organized in, or under the law of, the Commonwealth of Puerto Rico, and",
     "with respect to which the requirements of subparagraphs (A), (B), and (C) of section 881(b)(1) are met for the taxable year,",
     "subsection (a) shall be applied for such taxable year by substituting “10 percent” for “30 percent”.",
     "If, on or after the date of the enactment of this paragraph, an increase in the rate of the Commonwealth of Puerto Rico’s withholding tax which is generally applicable to dividends paid to United States corporations not engaged in a trade or business in the Commonwealth to a rate greater than 10 percent takes effect, this paragraph shall not apply to dividends received on or after the effective date of the increase."]
  -- US:1443
  | .foreignExempt =>
    ["In the case of income of a foreign organization subject to the tax imposed by section 511, this chapter shall apply to income includible under section 512 in computing its unrelated business taxable income, but only to the extent and subject to such conditions as may be provided under regulations prescribed by the Secretary.",
     "In the case of income of a foreign organization subject to the tax imposed by section 4948(a), this chapter shall apply, except that the deduction and withholding shall be at the rate of 4 percent and shall be subject to such conditions as may be provided under regulations prescribed by the Secretary."]
  -- US:1444
  | .virginLimit =>
    ["For purposes of determining the withholding tax liability incurred in the Virgin Islands pursuant to this title (as made applicable to the Virgin Islands) with respect to amounts received from sources within the Virgin Islands by citizens and resident alien individuals of the United States, and corporations organized in the United States, the rate of withholding tax under sections 1441 and 1442 on income subject to tax under section 871(a)(1) or 881 shall not exceed the rate of tax on such income under section 871(a)(1) or 881, as the case may be."]
  -- US:881
  | .corporateNEC =>
    ["Except as provided in subsection (c), there is hereby imposed for each taxable year a tax of 30 percent of the amount received from sources within the United States by a foreign corporation as—",
     "interest (other than original issue discount as defined in section 1273), dividends, rents, salaries, wages, premiums, annuities, compensations, remunerations, emoluments, and other fixed or determinable annual or periodical gains, profits, and income,",
     "gains described in section 631(b) or (c),",
     "in the case of—",
     "a sale or exchange of an original issue discount obligation, the amount of the original issue discount accruing while such obligation was held by the foreign corporation (to the extent such discount was not theretofore taken into account under subparagraph (B)), and",
     "a payment on an original issue discount obligation, an amount equal to the original issue discount accruing while such obligation was held by the foreign corporation (except that such original issue discount shall be taken into account under this subparagraph only to the extent such discount was not theretofore taken into account under this subparagraph and only to the extent that the tax thereon does not exceed the payment less the tax imposed by paragraph (1) thereon), and",
     "gains from the sale or exchange after October 4, 1966 , of patents, copyrights, secret processes and formulas, good will, trademarks, trade brands, franchises, and other like property, or of any interest in any such property, to the extent such gains are from payments which are contingent on the productivity, use, or disposition of the property or interest sold or exchanged,",
     "but only to the extent the amount so received is not effectively connected with the conduct of a trade or business within the United States.",
     "For purposes of this section and section 884, a corporation created or organized in Guam, American Samoa, the Northern Mariana Islands, or the Virgin Islands or under the law of any such possession shall not be treated as a foreign corporation for any taxable year if—",
     "at all times during such taxable year less than 25 percent in value of the stock of such corporation is beneficially owned (directly or indirectly) by foreign persons,",
     "at least 65 percent of the gross income of such corporation is shown to the satisfaction of the Secretary to be effectively connected with the conduct of a trade or business in such a possession or the United States for the 3-year period ending with the close of the taxable year of such corporation (or for such part of such period as the corporation or any predecessor has been in existence), and",
     "no substantial part of the income of such corporation is used (directly or indirectly) to satisfy obligations to persons who are not bona fide residents of such a possession or the United States.",
     "If dividends are received during a taxable year by a corporation—",
     "created or organized in, or under the law of, the Commonwealth of Puerto Rico, and",
     "with respect to which the requirements of subparagraphs (A), (B), and (C) of paragraph (1) are met for the taxable year,",
     "subsection (a) shall be applied for such taxable year by substituting “10 percent” for “30 percent”.",
     "If, on or after the date of the enactment of this paragraph, an increase in the rate of the Commonwealth of Puerto Rico’s withholding tax which is generally applicable to dividends paid to United States corporations not engaged in a trade or business in the Commonwealth to a rate greater than 10 percent takes effect, this paragraph shall not apply to dividends received on or after the effective date of the increase.",
     "For purposes of paragraph (1), the term “foreign person” means any person other than—",
     "a United States person, or",
     "a person who would be a United States person if references to the United States in section 7701 included references to a possession of the United States.",
     "For purposes of paragraph (1), the rules of section 318(a)(2) shall apply except that “5 percent” shall be substituted for “50 percent” in subparagraph (C) thereof.",
     "In the case of any portfolio interest received by a foreign corporation from sources within the United States, no tax shall be imposed under paragraph (1) or (3) of subsection (a).",
     "For purposes of this subsection, the term “portfolio interest” means any interest (including original issue discount) which—",
     "would be subject to tax under subsection (a) but for this subsection, and",
     "is paid on an obligation—",
     "which is in registered form, and",
     "with respect to which—",
     "the person who would otherwise be required to deduct and withhold tax from such interest under section 1442(a) receives a statement which meets the requirements of section 871(h)(5) that the beneficial owner of the obligation is not a United States person, or",
     "the Secretary has determined that such a statement is not required in order to carry out the purposes of this subsection.",
     "For purposes of this subsection, the term “portfolio interest” shall not include any portfolio interest which—",
     "except in the case of interest paid on an obligation of the United States, is received by a bank on an extension of credit made pursuant to a loan agreement entered into in the ordinary course of its trade or business,",
     "is received by a 10-percent shareholder (within the meaning of section 871(h)(3)(B)), or",
     "is received by a controlled foreign corporation from a related person (within the meaning of section 864(d)(4)).",
     "For purposes of this subsection, the term “portfolio interest” shall not include any interest which is treated as not being portfolio interest under the rules of section 871(h)(4).",
     "In the case of any portfolio interest received by a controlled foreign corporation, the following provisions shall not apply:",
     "Subparagraph (A) of section 954(b)(3) (relating to exception where foreign base company income is less than 5 percent or $1,000,000).",
     "Paragraph (4) of section 954(b) (relating to exception for certain income subject to high foreign taxes).",
     "Clause (i) of section 954(c)(3)(A) (relating to certain income received from related persons).",
     "For purposes of this subsection, the term “controlled foreign corporation” has the meaning given to such term by section 957(a).",
     "Under rules similar to the rules of section 871(h)(6), the Secretary may provide that this subsection shall not apply to payments of interest described in section 871(h)(6).",
     "For purposes of this subsection, the term “registered form” has the meaning given such term by section 163(f).",
     "No tax shall be imposed under paragraph (1) or (3) of subsection (a) on any amount described in section 871(i)(2).",
     "Except as provided in subparagraph (B), no tax shall be imposed under paragraph (1) of subsection (a) on any interest-related dividend (as defined in section 871(k)(1)) received from a regulated investment company.",
     "Subparagraph (A) shall not apply—",
     "to any dividend referred to in section 871(k)(1)(B), and",
     "to any interest-related dividend received by a controlled foreign corporation (within the meaning of section 957(a)) to the extent such dividend is attributable to interest received by the regulated investment company from a person who is a related person (within the meaning of section 864(d)(4)) with respect to such controlled foreign corporation.",
     "The rules of subsection (c)(5)(A) shall apply to any interest-related dividend received by a controlled foreign corporation (within the meaning of section 957(a)) to the extent such dividend is attributable to interest received by the regulated investment company which is described in clause (ii) of section 871(k)(1)(E) (and not described in clause (i) or (iii) of such section).",
     "No tax shall be imposed under paragraph (1) of subsection (a) on any short-term capital gain dividend (as defined in section 871(k)(2)) received from a regulated investment company.",
     "For doubling of tax on corporations of certain foreign countries, see section 891. For special rules for original issue discount, see section 871(g)."]
  -- US:887
  | .cargoGross =>
    ["In the case of any nonresident alien individual or foreign corporation, there is hereby imposed for each taxable year a tax equal to 4 percent of such individual’s or corporation’s United States source gross transportation income for such taxable year.",
     "Except as provided in paragraphs (2) and (3), the term “United States source gross transportation income” means any gross income which is transportation income (as defined in section 863(c)(3)) to the extent such income is treated as from sources in the United States under section 863(c)(2). To the extent provided in regulations, such term does not include any income of a kind to which an exemption under paragraph (1) or (2) of section 883(a) would not apply.",
     "The term “United States source gross transportation income” shall not include any income taxable under section 871(b) or 882.",
     "The term “United States source gross transportation income” does not include any income taxable in a possession of the United States under the provisions of this title as made applicable in such possession.",
     "For purposes of this chapter, United States source gross transportation income of any taxpayer shall not be treated as effectively connected with the conduct of a trade or business in the United States unless—",
     "the taxpayer has a fixed place of business in the United States involved in the earning of United States source gross transportation income, and",
     "substantially all of the United States source gross transportation income (determined without regard to paragraph (2)) of the taxpayer is attributable to regularly scheduled transportation (or, in the case of income from the leasing of a vessel or aircraft, is attributable to a fixed place of business in the United States).",
     "Any income taxable under this section shall not be taxable under section 871, 881, or 882."]
  -- US:876
  | .alienInPossession =>
    ["This subpart shall not apply to any alien individual who is a bona fide resident of Puerto Rico, Guam, American Samoa, or the Northern Mariana Islands during the entire taxable year and such alien shall be subject to the tax imposed by section 1.",
     "For exclusion from gross income of income derived from sources within—",
     "Guam, American Samoa, and the Northern Mariana Islands, see section 931, and",
     "Puerto Rico, see section 933."]
  -- US:931
  | .specifiedIsland =>
    ["In the case of an individual who is a bona fide resident of a specified possession during the entire taxable year, gross income shall not include—",
     "income derived from sources within any specified possession, and",
     "income effectively connected with the conduct of a trade or business by such individual within any specified possession.",
     "An individual shall not be allowed—",
     "as a deduction from gross income any deductions (other than the deduction under section 151, relating to personal exemptions), or",
     "any credit,",
     "properly allocable or chargeable against amounts excluded from gross income under this section.",
     "For purposes of this section, the term “specified possession” means Guam, American Samoa, and the Northern Mariana Islands.",
     "Amounts paid for services performed as an employee of the United States (or any agency thereof) shall be treated as not described in paragraph (1) or (2) of subsection (a)."]
  -- US:933
  | .puertoDeparture =>
    ["The following items shall not be included in gross income and shall be exempt from taxation under this subtitle:",
     "In the case of an individual who is a bona fide resident of Puerto Rico during the entire taxable year, income derived from sources within Puerto Rico (except amounts received for services performed as an employee of the United States or any agency thereof); but such individual shall not be allowed as a deduction from his gross income any deductions (other than the deduction under section 151, relating to personal exemptions), or any credit, properly allocable to or chargeable against amounts excluded from gross income under this paragraph.",
     "In the case of an individual citizen of the United States who has been a bona fide resident of Puerto Rico for a period of at least 2 years before the date on which he changes his residence from Puerto Rico, income derived from sources therein (except amounts received for services performed as an employee of the United States or any agency thereof) which is attributable to that part of such period of Puerto Rican residence before such date; but such individual shall not be allowed as a deduction from his gross income any deductions (other than the deduction for personal exemptions under section 151), or any credit, properly allocable to or chargeable against amounts excluded from gross income under this paragraph."]
  -- US:937
  | .territoryTests =>
    ["For purposes of this subpart, section 865(g)(3), section 876, section 881(b), paragraphs (2) and (3) of section 901(b), section 957(c), section 3401(a)(8)(C), and section 7654(a), except as provided in regulations, the term “bona fide resident” means a person—",
     "who is present for at least 183 days during the taxable year in Guam, American Samoa, the Northern Mariana Islands, Puerto Rico, or the Virgin Islands, as the case may be, and",
     "who does not have a tax home (determined under the principles of section 911(d)(3) without regard to the second sentence thereof) outside such specified possession during the taxable year and does not have a closer connection (determined under the principles of section 7701(b)(3)(B)(ii)) to the United States or a foreign country than to such specified possession.",
     "For purposes of paragraph (1), the determination as to whether a person is present for any day shall be made under the principles of section 7701(b).",
     "Except as provided in regulations, for purposes of this title—",
     "except as provided in paragraph (2), rules similar to the rules for determining whether income is income from sources within the United States or is effectively connected with the conduct of a trade or business within the United States shall apply for purposes of determining whether income is from sources within a possession specified in subsection (a)(1) or effectively connected with the conduct of a trade or business within any such possession, and",
     "any income treated as income from sources within the United States or as effectively connected with the conduct of a trade or business within the United States shall not be treated as income from sources within any such possession or as effectively connected with the conduct of a trade or business within any such possession.",
     "If, for any taxable year, an individual takes the position for United States income tax reporting purposes that the individual became, or ceases to be, a bona fide resident of a possession specified in subsection (a)(1), such individual shall file with the Secretary, at such time and in such manner as the Secretary may prescribe, notice of such position.",
     "If, for any of an individual’s 3 taxable years ending before the individual’s first taxable year ending after the date of the enactment of this subsection, the individual took a position described in paragraph (1), the individual shall file with the Secretary, at such time and in such manner as the Secretary may prescribe, notice of such position."]
  -- US:932
  | .virginPayment =>
    ["This subsection shall apply to an individual for the taxable year if—",
     "such individual—",
     "is a citizen or resident of the United States (other than a bona fide resident of the Virgin Islands during the entire taxable year), and",
     "has income derived from sources within the Virgin Islands, or effectively connected with the conduct of a trade or business within such possession, for the taxable year, or",
     "such individual files a joint return for the taxable year with an individual described in subparagraph (A).",
     "Each individual to whom this subsection applies for the taxable year shall file his income tax return for the taxable year with both the United States and the Virgin Islands.",
     "In the case of an individual to whom this subsection applies in a taxable year for purposes of so much of this title (other than this section and section 7654) as relates to the taxes imposed by this chapter, the United States shall be treated as including the Virgin Islands.",
     "Each individual to whom subsection (a) applies for the taxable year shall pay the applicable percentage of the taxes imposed by this chapter for such taxable year (determined without regard to paragraph (3)) to the Virgin Islands.",
     "For purposes of paragraph (1), the term “applicable percentage” means the percentage which Virgin Islands adjusted gross income bears to adjusted gross income.",
     "For purposes of subparagraph (A), the term “Virgin Islands adjusted gross income” means adjusted gross income determined by taking into account only income derived from sources within the Virgin Islands and deductions properly apportioned or allocable thereto.",
     "There shall be allowed as a credit against the tax imposed by this chapter for the taxable year an amount equal to the taxes required to be paid to the Virgin Islands under paragraph (1) which are so paid.",
     "This subsection shall apply to an individual for the taxable year if—",
     "such individual is a bona fide resident of the Virgin Islands during the entire taxable year, or",
     "such individual files a joint return for the taxable year with an individual described in subparagraph (A).",
     "Each individual to whom this subsection applies for the taxable year shall file an income tax return for the taxable year with the Virgin Islands.",
     "In the case of an individual to whom this subsection applies in a taxable year for purposes of so much of this title (other than this section and section 7654) as relates to the taxes imposed by this chapter, the Virgin Islands shall be treated as including the United States.",
     "In the case of an individual—",
     "who is a bona fide resident of the Virgin Islands during the entire taxable year,",
     "who, on his return of income tax to the Virgin Islands, reports income from all sources and identifies the source of each item shown on such return, and",
     "who fully pays his tax liability referred to in section 934(a) to the Virgin Islands with respect to such income,",
     "for purposes of calculating income tax liability to the United States, gross income shall not include any amount included in gross income on such return, and allocable deductions and credits shall not be taken into account.",
     "In the case of a joint return, this section shall be applied on the basis of the residence of the spouse who has the greater adjusted gross income (determined without regard to community property laws) for the taxable year.",
     "In applying this section for purposes of determining income tax liability incurred to the Virgin Islands, the provisions of this section shall not be affected by the provisions of Federal law referred to in section 934(a)."]
  -- US:934
  | .viTaxRestriction =>
    ["Tax liability incurred to the Virgin Islands pursuant to this subtitle, as made applicable in the Virgin Islands by the Act entitled “An Act making appropriations for the naval service for the fiscal year ending June 30, 1922 , and for other purposes”, approved July 12, 1921 ( 48 U.S.C. 1397 ), or pursuant to section 28(a) of the Revised Organic Act of the Virgin Islands, approved July 22, 1954 ( 48 U.S.C. 1642 ), shall not be reduced or remitted in any way, directly or indirectly, whether by grant, subsidy, or other similar payment, by any law enacted in the Virgin Islands, except to the extent provided in subsection (b).",
     "Except as provided in paragraph (2), subsection (a) shall not apply with respect to so much of the tax liability referred to in subsection (a) as is attributable to income derived from sources within the Virgin Islands or income effectively connected with the conduct of a trade or business within the Virgin Islands.",
     "Paragraph (1) shall not apply to any liability payable to the Virgin Islands under section 932(b).",
     "In the case of a qualified foreign corporation, subsection (a) shall not apply with respect to so much of the tax liability referred to in subsection (a) as is attributable to income which is derived from sources outside the United States and which is not effectively connected with the conduct of a trade or business within the United States.",
     "For purposes of subparagraph (A), the term “qualified foreign corporation” means any foreign corporation if less than 10 percent of—",
     "the total voting power of the stock of such corporation, and",
     "the total value of the stock of such corporation, is owned or treated as owned (within the meaning of section 958) by 1 or more United States persons.",
     "The determination as to whether income is derived from sources within the United States or is effectively connected with the conduct of a trade or business within the United States shall be made under regulations prescribed by the Secretary."]
  -- US:7654
  | .treasuryTransfer =>
    ["The net collection of taxes imposed by chapter 1 for each taxable year with respect to an individual to whom section 931 or 932(c) applies shall be covered into the Treasury of the specified possession of which such individual is a bona fide resident.",
     "For purposes of this section—",
     "In determining net collections for a taxable year, an appropriate adjustment shall be made for credits allowed against the tax liability and refunds made of income taxes for the taxable year.",
     "The term “specified possession” means Guam, American Samoa, the Northern Mariana Islands, and the Virgin Islands.",
     "The transfers of funds between the United States and any specified possession required by this section shall be made not less frequently than annually.",
     "In addition to the amount determined under subsection (a), the United States shall pay to each specified possession at such times and in such manner as determined by the Secretary—",
     "the amount of the taxes deducted and withheld by the United States under chapter 24 with respect to compensation paid to members of the Armed Forces who are stationed in such possession but who have no income tax liability to such possession with respect to such compensation by reason of the Servicemembers Civil Relief Act ( 50 U.S.C. 3901 et seq.), and",
     "the amount of the taxes deducted and withheld under chapter 24 with respect to amounts paid for services performed as an employee of the United States (or any agency thereof) in a specified possession with respect to an individual unless section 931 or 932(c) applies.",
     "The Secretary shall prescribe such regulations as may be necessary to carry out the provisions of this section and sections 931 and 932, including regulations prohibiting the rebate of taxes covered over which are allocable to United States source income and prescribing the information which the individuals to whom such sections may apply shall furnish to the Secretary."]
  -- US:6688
  | .islandNoticeFailure =>
    ["In addition to any criminal penalty provided by law, any person described in section 7654(a) who is required under section 937(c) or by regulations prescribed under section 7654 to furnish information and who fails to comply with such requirement at the time prescribed by such regulations unless it is shown that such failure is due to reasonable cause and not to willful neglect, shall pay (upon notice and demand by the Secretary and in the same manner as tax) a penalty of $1,000 for each such failure."]
  -- US:6050H
  | .mortgageReceipt =>
    ["Any person—",
     "who is engaged in a trade or business, and",
     "who, in the course of such trade or business, receives from any individual interest aggregating $600 or more for any calendar year on any mortgage,",
     "shall make the return described in subsection (b) with respect to each individual from whom such interest was received at such time as the Secretary may by regulations prescribe.",
     "A return is described in this subsection if such return—",
     "is in such form as the Secretary may prescribe,",
     "contains—",
     "the name and address of the individual from whom the interest described in subsection (a)(2) was received,",
     "the amount of such interest (other than points) received for the calendar year,",
     "the amount of points on the mortgage received during the calendar year and whether such points were paid directly by the borrower,",
     "the amount of outstanding principal on the mortgage as of the beginning of such calendar year,",
     "the date of the origination of the mortgage,",
     "the address (or other description in the case of property without an address) of the property which secures the mortgage, and",
     "such other information as the Secretary may prescribe.",
     "For purposes of subsection (a)—",
     "The term “person” includes any governmental unit (and any agency or instrumentality thereof).",
     "In the case of a governmental unit or any agency or instrumentality thereof—",
     "subsection (a) shall be applied without regard to the trade or business requirement contained therein, and",
     "any return required under subsection (a) shall be made by the officer or employee appropriately designated for the purpose of making such return.",
     "Every person required to make a return under subsection (a) shall furnish to each individual whose name is required to be set forth in such return a written statement showing—",
     "the name, address, and phone number of the information contact of the person required to make such return, and",
     "the aggregate amount of interest described in subsection (a)(2) (other than points) received by the person required to make such return from the individual to whom the statement is required to be furnished (and the information required under subparagraphs (C), (D), (E), and (F) of subsection (b)(2)).",
     "The written statement required under the preceding sentence shall be furnished on or before January 31 of the year following the calendar year for which the return under subsection (a) was required to be made.",
     "For purposes of this section, except as provided in regulations prescribed by the Secretary, the term “mortgage” means any obligation secured by real property.",
     "Except to the extent provided in regulations prescribed by the Secretary, in the case of interest received by any person on behalf of another person, only the person first receiving such interest shall be required to make the return under subsection (a).",
     "For purposes of subsection (a), an amount received by a cooperative housing corporation from a tenant-stockholder shall be deemed to be interest received on a mortgage in the course of a trade or business engaged in by such corporation, to the extent of the tenant-stockholder’s proportionate share of interest described in section 216(a)(2). Terms used in the preceding sentence shall have the same meanings as when used in section 216.",
     "The Secretary may prescribe, by regulations, that any person who, in the course of a trade or business, receives from any individual premiums for mortgage insurance aggregating $600 or more for any calendar year, shall make a return with respect to each such individual. Such return shall be in such form, shall be made at such time, and shall contain such information as the Secretary may prescribe.",
     "Every person required to make a return under paragraph (1) shall furnish to each individual with respect to whom a return is made a written statement showing such information as the Secretary may prescribe. Such written statement shall be furnished on or before January 31 of the year following the calendar year for which the return under paragraph (1) was required to be made.",
     "For purposes of this subsection—",
     "rules similar to the rules of subsection (c) shall apply, and",
     "the term “mortgage insurance” means—",
     "mortgage insurance provided by the Department of Veterans Affairs, the Federal Housing Administration, or the Rural Housing Service, and",
     "private mortgage insurance (as defined by section 2 of the Homeowners Protection Act of 1998 ( 12 U.S.C. 4901 ), as in effect on the date of the enactment of this subsection)."]
  -- CA:18631@RTC18631.20101442
  | .copyOfMortgage =>
    ["(a) This article does not apply to any payment of interest obligations not taxable under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001).",
     "(b) Except as otherwise provided, every person required to file an information return with the Secretary of the Treasury under any of the federal sections listed in subdivision (c) may be required to file a copy of the federal information return with the Franchise Tax Board at the time and in the manner as it may, by forms and instructions, require.",
     "(c) Subdivision (b) shall apply to each of the following:",
     "(1) Section 6034A of the Internal Revenue Code, relating to information to beneficiaries of estates and trusts.",
     "(2) Section 6039 of the Internal Revenue Code, relating to returns required in connection with certain options.",
     "(3) Section 6039C of the Internal Revenue Code, relating to returns with respect to foreign persons holding direct investments in United States real property interests, if that person holds a direct investment in a California real property as defined in Section 18662.",
     "(4) Section 6041 of the Internal Revenue Code, relating to information at source.",
     "(5) Section 6041A of the Internal Revenue Code, relating to returns regarding payments of remuneration for services and direct sales, except that no return or statement shall be required with respect to direct sales pursuant to Section 6041A(b) of the Internal Revenue Code.",
     "(6) Section 6042 of the Internal Revenue Code, relating to returns regarding payments of dividends and corporate earnings and profits.",
     "(7) Section 6045 of the Internal Revenue Code, relating to returns of brokers.",
     "(8) Section 6049 of the Internal Revenue Code, relating to returns regarding payments of interest.",
     "(9) Section 6050H of the Internal Revenue Code, relating to returns relating to mortgage interest received in trade or business from individuals.",
     "(10) (A) Section 6050I of the Internal Revenue Code, relating to returns relating to cash received in trade or business, etc., except that Section 6050I(g) of the Internal Revenue Code, relating to cash received by criminal court, shall not apply.",
     "(B) (i) The Attorney General shall, upon court order following a showing ex parte to a magistrate of an articulable suspicion that an individual or entity has committed a felony offense to which a federal information return is related, be provided a copy of a federal information return filed with the Franchise Tax Board under this paragraph. The Attorney General may make a return or information therefrom available to a district attorney subject to regulations promulgated by the Attorney General. The regulations shall require the district attorney seeking the return or information to specify in writing the specific reasons for believing that a felony offense has been committed to which the return or information is related.",
     "(ii) Any information or return obtained by the Attorney General or a district attorney pursuant to this subparagraph shall be confidential and used only for investigative or prosecutorial purposes.",
     "(11) Section 6050J of the Internal Revenue Code, relating to returns relating to foreclosures and abandonments of security.",
     "(12) (A) Section 6050K of the Internal Revenue Code, relating to returns relating to exchanges of certain partnership interests.",
     "(B) In addition to the general requirement under subparagraph (A), a transferor of a partnership interest shall be required to notify the partnership of that exchange in accordance with Section 6050K(c) of the Internal Revenue Code.",
     "(13) Section 6050L of the Internal Revenue Code, relating to returns relating to certain donated property.",
     "(14) Section 6050N of the Internal Revenue Code, relating to returns regarding payments of royalties.",
     "(15) Section 6050P of the Internal Revenue Code, relating to returns relating to the cancellation of indebtedness by certain entities.",
     "(16) Section 6050Q of the Internal Revenue Code, relating to certain long-term care benefits.",
     "(17) Section 6050R of the Internal Revenue Code, relating to returns relating to certain purchases of fish.",
     "(18) Section 6050S of the Internal Revenue Code, relating to returns relating to higher education tuition and related expenses.",
     "(19) Section 6052 of the Internal Revenue Code, relating to returns regarding payment of wages in the form of group-term life insurance.",
     "(20) Section 6034(a) of the Internal Revenue Code, relating to returns of split-interest trusts.",
     "(21) Section 6039I of the Internal Revenue Code, relating to returns and records with respect to employer-owned life insurance contracts.",
     "(22) Section 6039J of the Internal Revenue Code, relating to information reporting with respect to commodity credit corporation transactions.",
     "(23) Section 6050V of the Internal Revenue Code, relating to returns relating to applicable insurance contracts in which certain exempt organizations hold interests.",
     "(24) Section 6050W of the Internal Revenue Code, relating to returns relating to payments made in settlement of payment card and third party network transactions.",
     "(25) Any information return that is required to be filed with the Secretary of the Treasury pursuant to a provision of Part III of Subchapter A of Chapter 61 of Subtitle F (commencing with Section 6031) of the Internal Revenue Code that is added to the Internal Revenue Code by a public law enacted on or after January 1, 2009.",
     "(d) Every person required to make a return under subdivision (b) shall also furnish a statement to each person whose name is required to be set forth in the return, as required to do so by the Internal Revenue Code."]
  -- US:6050J
  | .abandonSecurity =>
    ["Any person who, in connection with a trade or business conducted by such person, lends money secured by property and who—",
     "in full or partial satisfaction of any indebtedness, acquires an interest in any property which is security for such indebtedness, or",
     "has reason to know that the property in which such person has a security interest has been abandoned,",
     "shall make a return described in subsection (c) with respect to each of such acquisitions or abandonments, at such time as the Secretary may by regulations prescribe.",
     "Subsection (a) shall not apply to any loan to an individual secured by an interest in tangible personal property which is not held for investment and which is not used in a trade or business.",
     "The return required under subsection (a) with respect to any acquisition or abandonment of property—",
     "shall be in such form as the Secretary may prescribe,",
     "shall contain—",
     "the name and address of each person who is a borrower with respect to the indebtedness which is secured,",
     "a general description of the nature of such property and such indebtedness,",
     "in the case of a return required under subsection (a)(1)—",
     "the amount of such indebtedness at the time of such acquisition, and",
     "the amount of indebtedness satisfied in such acquisition,",
     "in the case of a return required under subsection (a)(2), the amount of such indebtedness at the time of such abandonment, and",
     "such other information as the Secretary may prescribe.",
     "For purposes of this section—",
     "The term “person” includes any governmental unit (and any agency or instrumentality thereof).",
     "In the case of a governmental unit or any agency or instrumentality thereof—",
     "subsection (a) shall be applied without regard to the trade or business requirement contained therein, and",
     "any return under this section shall be made by the officer or employee appropriately designated for the purpose of making such return.",
     "Every person required to make a return under subsection (a) shall furnish to each person whose name is required to be set forth in such return a written statement showing the name, address, and phone number of the information contact of the person required to make such return. The written statement required under the preceding sentence shall be furnished to the person on or before January 31 of the year following the calendar year for which the return under subsection (a) was made.",
     "To the extent provided by regulations prescribed by the Secretary, any transfer of the property which secures the indebtedness to a person other than the lender shall be treated as an abandonment of such property."]
  -- US:6050P
  | .releaseLoan =>
    ["Any applicable entity which discharges (in whole or in part) the indebtedness of any person during any calendar year shall make a return (at such time and in such form as the Secretary may by regulations prescribe) setting forth—",
     "the name, address, and TIN of each person whose indebtedness was discharged during such calendar year,",
     "the date of the discharge and the amount of the indebtedness discharged, and",
     "such other information as the Secretary may prescribe.",
     "Subsection (a) shall not apply to any discharge of less than $600.",
     "For purposes of this section—",
     "The term “applicable entity” means—",
     "an executive, judicial, or legislative agency (as defined in section 3701(a)(4) of title 31 , United States Code), and",
     "an applicable financial entity.",
     "The term “applicable financial entity” means—",
     "any financial institution described in section 581 or 591(a) and any credit union,",
     "the Federal Deposit Insurance Corporation, the Resolution Trust Corporation, the National Credit Union Administration, and any other Federal executive agency (as defined in section 6050M), and any successor or subunit of any of the foregoing,",
     "any other corporation which is a direct or indirect subsidiary of an entity referred to in subparagraph (A) but only if, by virtue of being affiliated with such entity, such other corporation is subject to supervision and examination by a Federal or State agency which regulates entities referred to in subparagraph (A), and",
     "any organization a significant trade or business of which is the lending of money.",
     "In the case of an entity described in paragraph (1)(A) or (2)(B), any return under this section shall be made by the officer or employee appropriately designated for the purpose of making such return.",
     "Every applicable entity required to make a return under subsection (a) shall furnish to each person whose name is required to be set forth in such return a written statement showing—",
     "the name and address of the entity required to make such return, and",
     "the information required to be shown on the return with respect to such person.",
     "The written statement required under the preceding sentence shall be furnished to the person on or before January 31 of the year following the calendar year for which the return under subsection (a) was made.",
     "In lieu of making a return required under subsection (a), an agency described in subsection (c)(1)(A) may submit to the Secretary (at such time and in such form as the Secretary may by regulations prescribe) information sufficient for the Secretary to complete such a return on behalf of such agency. Upon receipt of such information, the Secretary shall complete such return and provide a copy of such return to such agency."]
  -- US:6045A
  | .toAnotherBroker =>
    ["Every applicable person which transfers to a broker (as defined in section 6045(c)(1)) a covered security (as defined in section 6045(g)(3)) in the hands of such applicable person shall furnish to such broker a written statement in such manner and setting forth such information as the Secretary may by regulations prescribe for purposes of enabling such broker to meet the requirements of section 6045(g).",
     "For purposes of subsection (a), the term “applicable person” means—",
     "any broker (as defined in section 6045(c)(1)), and",
     "any other person as provided by the Secretary in regulations.",
     "Except as otherwise provided by the Secretary, any statement required by subsection (a) shall be furnished not later than 15 days after the date of the transfer described in such subsection.",
     "Any broker, with respect to any transfer (which is not part of a sale or exchange executed by such broker) during a calendar year of a covered security which is a digital asset from an account maintained by such broker to an account which is not maintained by, or an address not associated with, a person that such broker knows or has reason to know is also a broker, shall make a return for such calendar year, in such form as determined by the Secretary, showing the information otherwise required to be furnished with respect to transfers subject to subsection (a)."]
  -- US:6045B
  | .issuerNotification =>
    ["According to the forms or regulations prescribed by the Secretary, any issuer of a specified security shall make a return setting forth—",
     "a description of any organizational action which affects the basis of such specified security of such issuer,",
     "the quantitative effect on the basis of such specified security resulting from such action, and",
     "such other information as the Secretary may prescribe.",
     "Any return required by subsection (a) shall be filed not later than the earlier of—",
     "45 days after the date of the action described in subsection (a), or",
     "January 15 of the year following the calendar year during which such action occurred.",
     "According to the forms or regulations prescribed by the Secretary, every person required to make a return under subsection (a) with respect to a specified security shall furnish to the nominee with respect to the specified security (or certificate holder if there is no nominee) a written statement showing—",
     "the name, address, and phone number of the information contact of the person required to make such return,",
     "the information required to be shown on such return with respect to such security, and",
     "such other information as the Secretary may prescribe.",
     "The written statement required under the preceding sentence shall be furnished to the holder on or before January 15 of the year following the calendar year during which the action described in subsection (a) occurred.",
     "For purposes of this section, the term “specified security” has the meaning given such term by section 6045(g)(3)(B). No return shall be required under this section with respect to actions described in subsection (a) with respect to a specified security which occur before the applicable date (as defined in section 6045(g)(3)(C)) with respect to such security.",
     "The Secretary may waive the requirements under subsections (a) and (c) with respect to a specified security, if the person required to make the return under subsection (a) makes publicly available, in such form and manner as the Secretary determines necessary to carry out the purposes of this section—",
     "the name, address, phone number, and email address of the information contact of such person, and",
     "the information described in paragraphs (1), (2), and (3) of subsection (a)."]
end TaxLaw.RealEstateLaw
