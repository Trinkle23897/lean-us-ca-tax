import TaxLaw.CountyDecisionDeadline
import TaxLaw.CountyDisclosures
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure HearingDisclosure where
  accessRefused : Bool
  usedAtAppeal : Bool
  continuanceRequested : Bool
  reasonableDays : Nat
  hearingCase : Option DecisionCase
  deriving Repr, ToJson, FromJson
def compelledContinuance (duty : Bool) (h : HearingDisclosure) :=
  duty && h.accessRefused && h.usedAtAppeal && h.continuanceRequested
def disclosureExtension (duty : Bool) (h : HearingDisclosure) :=
  let due := h.hearingCase.map (fun c => California.Statute.plusDays h.reasonableDays (decisionClock c))
  regionalRow (duty && h.accessRefused && h.usedAtAppeal) "On affected party's request grant reasonable continuance. Extend 1604(c) by same time." ++
    deadlineOptionRow (compelledContinuance duty h) due
inductive LocalRecipient where
  | publicVisitor | assesseeOrDesignee | otherAssessor | police | grandJury | supervisorOffice | recorder
  | controller | controllerStaff | probateReferee | ftbEmployee | cdtfa | financialAppraiser | transportation
  | generalServices | highSpeedRail | boe | lands | socialServices | childSupport | water | authorizedStateBody
  | collector | cityFinanceDesignee
  deriving Repr, DecidableEq, ToJson, FromJson
inductive AssessorInquiry where
  | investigation25303 | transferTax | unrecordedTransferTax | taxPostponement | taxAdministration | withinAuthorization
  | delinquentUnsecuredLien | defaultPart6 | documentary11901 | other
  deriving Repr, DecidableEq, ToJson, FromJson
def paysAgency (k : LocalRecipient) :=
  [LocalRecipient.financialAppraiser,.transportation,.generalServices,.highSpeedRail,.lands,.water].contains k
def agencyDisclosure (expanded : Bool) (k : LocalRecipient) (p : AssessorInquiry) : Bool :=
  match k with
  | .police | .grandJury | .controller | .boe | .probateReferee => true
  | .supervisorOffice => p == .investigation25303
  | .ftbEmployee => p == .taxAdministration
  | .authorizedStateBody => p == .withinAuthorization
  | .recorder => expanded && (p == .transferTax || p == .unrecordedTransferTax)
  | .controllerStaff => expanded && p == .taxPostponement
  | .cdtfa | .socialServices | .childSupport => expanded
  | _ => expanded && paysAgency k
structure AssessmentAccess where
  requester : LocalRecipient
  purpose : AssessorInquiry
  recordKind : CountyMarket.Material
  population : Nat
  publicException : Bool
  appraisalData : Bool
  comparableSaleUsed : Bool
  ownAssessmentOrPenalty : Bool
  alsoConcernsAnother : Bool
  on408_1List : Bool
  courtOrderInLegalityChallenge : Bool
  enrolled : Bool
  written : Bool
  electronic : Bool
  needCertified : Bool
  perjuryAndConfidentialityCertified : Bool
  socialSecurityNumber : Bool
  copiesRequested : Bool
  provided : Bool
  requiredByLaw : Bool
  directCost : Nat
  developmentAndIndirect : Nat
  hearing : HearingDisclosure
  deriving Repr, ToJson, FromJson
def ownMaterial (x : AssessmentAccess) :=
  x.requester == .assesseeOrDesignee && x.ownAssessmentOrPenalty && !x.comparableSaleUsed &&
    (!x.alsoConcernsAnother || x.on408_1List || x.courtOrderInLegalityChallenge)
def comparableDisclosure (x : AssessmentAccess) := x.requester == .assesseeOrDesignee && x.comparableSaleUsed
def serviceCostBasis (x : AssessmentAccess) :=
  let electronic := ownMaterial x && x.electronic
  let charge := fun development => CountyMarket.feePermitted (x.requester == .boe)
    (x.requiredByLaw || comparableDisclosure x) development electronic
  if x.provided && charge true then some (x.developmentAndIndirect + (if charge false then x.directCost else 0))
  else none
def officeRecordRows (src : String) (x : AssessmentAccess) : Plan RegionalEffect :=
  let k := x.requester
  let p := x.purpose
  let big := x.population>4000000
  let index := x.recordKind == .successfulOwnerIndex
  let owner := x.recordKind == .ownerClaim
  let closed := owner || x.recordKind == .disabledClaim || !x.requiredByLaw
  let other := k == .otherAssessor && x.appraisalData
  let cost := x.directCost+x.developmentAndIndirect
  let official := agencyDisclosure true k p
  let market := comparableDisclosure x
  let self := ownMaterial x
  let request := self || market
  let electronic := self && x.electronic
  let written := self && x.written
  let delinquent := k == .collector && p == .delinquentUnsecuredLien && x.needCertified
  let secure := x.written && x.needCertified && x.perjuryAndConfidentialityCertified
  let defaulted := k == .collector && p == .defaultPart6 && secure
  let city := k == .cityFinanceDesignee
  let cityInvestigation := city && p == .unrecordedTransferTax
  let protectedCity := city && p == .documentary11901 && secure
  let detail := fun b => regionalRow b "Provide sale parties, location, date and all consideration. Withhold documents about others."
  let assigned := fun b => regionalRow b "Disclose, abstract or allow access to all records."
  let appraisal := fun b => regionalRow b "May furnish appraisal data to another assessor."
  let recipients := fun b => regionalRow b "Mark exempt property on roll and keep open index of successful homeowners."
  let protectId := fun b => regionalRow b "Exclude social security numbers. Preserve confidentiality." ++
    regionalRow (b && !x.socialSecurityNumber) "Furnish requested enforcement data."
  let paid := fun b => regionalAmount (b && x.provided) cost
  let costBasis := serviceCostBasis x
  match src with
  | "408" => ⟨src,[regionalRow (closed && !index) "Closed to general inspection subject to specific disclosure statutes." ++ recipients true,
      appraisal other,assigned official ++ paid (official && paysAgency k),
      regionalRow delinquent "Furnish delinquent unsecured roll preparation data including requested SSNs. Recover actual reasonable costs on lien under 2922(e)." ++ paid delinquent,
      detail market,regionalRow self "Permit inspection or copy including assessment workpapers, penalties and interest.",
      regionalRow written (if electronic then "Send electronically or mail. Inspection retained." else "Mail. Inspection retained."),
      regionalRow written "Transmit within reasonable time.",
      regionalRow electronic "For electronic delivery only qualifying developmental and indirect costs under 409." ++
        regionalAmount (electronic && costBasis.isSome) (costBasis.getD 0),
      regionalRow (x.enrolled && x.written && k == .assesseeOrDesignee) "Respond with permissible assessment support.",
      regionalRow (k == .assesseeOrDesignee && x.alsoConcernsAnother && !market && !x.on408_1List && !x.courtOrderInLegalityChallenge)
        "Withhold mixed nonmarket records.",regionalRow request "Allow inspection or copying as soon as reasonably possible.",
      regionalAmount (request && x.copiesRequested && x.provided && !electronic) x.directCost,
      disclosureExtension request x.hearing,protectId defaulted ++
        regionalRow (defaulted && !x.socialSecurityNumber) "Nonpublic even after transfer. Reimburse actual reasonable costs and recover on delinquent tax under 4112 and 4672.2." ++
        paid (defaulted && !x.socialSecurityNumber)]⟩
  | "408.2" => ⟨src,[recipients big ++ regionalRow (big && (index || (!closed && !x.publicException))) "Open to public inspection.",
      appraisal (big && other) ++ regionalRow (big && request) "Provide requested market data or allow own record inspection.",
      assigned (big && agencyDisclosure false k p),detail (big && market),parcelTest big]⟩
  | "408.3" =>
    let characteristics := x.recordKind == .characteristic
    let openInfo := characteristics && !x.publicException
    ⟨src,[regionalRow openInfo "Open to public inspection subject to 451, 481 and listed government provisions.",
      regionalRow characteristics "Includes dimensions, age, acreage, units, use, zoning and amenities.",
      regionalRow (characteristics && x.provided) "May charge fee reasonably related to total actual cost." ++ paid characteristics,
      regionalRow characteristics "Include developmental and indirect costs. Dedicate receipts solely to assessor information.",
      regionalRow characteristics "Assessment data updated intermittently. County and assessor immune for errors, omissions and approximations. Other liability not implied."]⟩
  | "408.4" => ⟨src,[assigned cityInvestigation,protectId protectedCity,
      paid (cityInvestigation || (protectedCity && !x.socialSecurityNumber))]⟩
  | _ => ⟨src,[regionalRow costBasis.isSome "County may charge fee reasonably related to actual cost.",
      regionalAmount costBasis.isSome (costBasis.getD 0),regionalRow costBasis.isSome "County use immaterial.",
      regionalRow true "No additional production duty.",parcelTest market,regionalRow (k == .boe) "Board requests excluded."]⟩
def requestedAssessment : AssessmentAccess :=
  ⟨.assesseeOrDesignee,.other,.optionalOther,4000001,false,true,false,true,false,false,false,true,true,true,
    false,false,false,true,true,false,200,150,⟨false,false,false,0,none⟩⟩
theorem electronic_assessor_charge :
    serviceCostBasis requestedAssessment = some 150 ∧
    serviceCostBasis {requestedAssessment with comparableSaleUsed := true} = none ∧
    serviceCostBasis {requestedAssessment with requester := .boe} = none := by decide

structure ListedTransfer where
  population1970 : Nat
  inCounty : Bool
  asOf : Date
  transferred : Date
  recorded : Option Date
  undivided : Bool
  partiesAvailable : Bool
  considerationKnown : Bool
  businessOrIncome : Bool
  salesInformation : Bool
  privateStatementItem : Bool
  inspectionCost : Nat
  deriving Repr, ToJson, FromJson
def publicTransferRows (src : String) (x : ListedTransfer) : Plan RegionalEffect :=
  let covered := x.population1970≥50000
  let quarter := Date.mk x.asOf.year (1+3*((x.asOf.month-1)/3)) 1
  let recorded := x.recorded.any (fun d => d.stamp<quarter.stamp)
  let listed := CountyMarket.transferList x.population1970
    (x.inCounty && Procedure.withinMonths x.transferred 24 x.asOf) x.undivided false
  let item := fun b => regionalRow (listed && b)
  let data := !x.privateStatementItem && (!x.businessOrIncome || x.salesInformation)
  ⟨src,[item true "Maintain transfer list for two years.",dueOn covered {quarter with day := 30} ++
    item recorded "Include in geographical quarterly revision.",item true "Required list fields subject to separate confidentiality limits.",
    item x.partiesAvailable "Transferor and transferee.",item true "Parcel number.",item true "Sales address.",
    item true "Transfer date.",item x.recorded.isSome "Recording date and reference.",item x.considerationKnown "Consideration.",
    item data "May add germane information." ++ item (!data) "Omit this field.",
    regionalRow covered "Public inspection. Maximum optional nonrefundable fee." ++ regionalAmount covered (min 1000 x.inspectionCost),
    parcelTest covered,item x.privateStatementItem "Omit nonpublic transferee statement data."]⟩
end TaxLaw.StateProcedureLaw
