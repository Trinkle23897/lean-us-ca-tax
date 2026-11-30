import TaxLaw.FranchiseRulemaking
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
inductive StateLicensor where
  | board22 | stateBar | realEstateBureau | insuranceCommissioner | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure StateLicenseInformation where
  day : Date
  licensor : StateLicensor
  licensee : Bool
  partnership : Bool
  activeStatusKnown : Bool
  subjectTo30Or1666_5 : Bool
  suppliedEIN : Option Date
  suppliedSSNOrITIN : Option Date
  noticeOfMissingItemPenaltyAnd30Days : Option Date
  assessmentMade : Bool
  penaltyNoticeAndDemand : Bool
  dataFurnishedPursuantToStatute : Bool
  deriving Repr, ToJson, FromJson
def licenseIdentifierDay (q : StateLicenseInformation) :=
  if q.partnership then q.suppliedEIN else q.suppliedSSNOrITIN
def licenseCurrentScope (q : StateLicenseInformation) :=
  q.day.valid && q.day.year ≥ 2023 && q.licensor != .other && q.licensee
def identifierRequired (q : StateLicenseInformation) :=
  licenseCurrentScope q && q.subjectTo30Or1666_5
def noRequiredIdentifier (q : StateLicenseInformation) (atDay : Date) :=
  (licenseIdentifierDay q).all (fun d => d.valid && d.stamp > atDay.stamp)
def identifierDueDate (q : StateLicenseInformation) : Option Date := do
  let notice ← q.noticeOfMissingItemPenaltyAnd30Days
  guard (identifierRequired q && notice.valid && notice.stamp ≤ q.day.stamp && noRequiredIdentifier q notice)
  return California.Statute.plusDays 30 notice
def pastIdentifierDue (q : StateLicenseInformation) :=
  (identifierDueDate q).any (fun d => d.stamp < q.day.stamp && noRequiredIdentifier q d)
def licensePenaltyAuthorized (q : StateLicenseInformation) :=
  pastIdentifierDue q && noRequiredIdentifier q q.day
def licenseInformationRows (src : String) (q : StateLicenseInformation) : Plan Effect :=
  let ok := licenseCurrentScope q
  let row := directRow
  let d := identifierDueDate q
  let missing := noRequiredIdentifier q q.day
  let penalty := licensePenaltyAuthorized q
  let payable := pastIdentifierDue q && q.assessmentMade && q.penaltyNoticeAndDemand
  ⟨src,[
    row ok "FTB may require the licensing board to supply information for every licensee.",
    row ok "Name.",row ok "All addresses of record.",row ok (if q.partnership then "Federal EIN." else "ITIN or SSN."),
    row ok "License type.",row ok "Effective date of license or renewal.",row ok "Expiration date.",
    row (ok && q.activeStatusKnown) "Active or inactive status.",row ok "New or renewal.",
    row (identifierRequired q) "FTB has the following discretionary remedies.",
    row (identifierRequired q && missing) "FTB may notify the licensee of the missing item, penalty and 30-day cure period." ++
      [clause d.isSome False (.deadline (d.getD q.day)),
       clause (ok && (licenseIdentifierDay q).any (fun t => !t.valid)) False (.review "Verify date the required identifier was supplied.")],
    row penalty "FTB may assess $100 after the cure period." ++
      row payable "Assessed penalty due on notice and demand." ++
      [clause (penalty || payable) False (.cents 10000),
       clause (pastIdentifierDue q && !missing) False (.review "Check timing and effect of the late cure on assessment.")],
    row q.dataFurnishedPursuantToStatute "This licensing data is excluded from public inspection."]⟩
def licenseCureExample : StateLicenseInformation :=
  ⟨⟨2025,4,1⟩,.board22,true,true,true,true,none,some ⟨2025,3,5⟩,some ⟨2025,3,1⟩,true,true,true⟩
theorem partnership_needs_ein_and_cure_period :
    licensePenaltyAuthorized licenseCureExample ∧
    !licensePenaltyAuthorized {licenseCureExample with day := ⟨2025,3,31⟩} ∧
    !licensePenaltyAuthorized {licenseCureExample with partnership := false} ∧
    !licensePenaltyAuthorized {licenseCureExample with suppliedEIN := some ⟨2025,3,31⟩} := by decide +kernel

inductive FTBPublication where
  | taxNews | californiaPackageX | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure PublicationShipment where
  item : FTBPublication
  publicDistributionSite : Bool
  preparationAndProductionCents : Nat
  handlingPrintingPostageAndOtherCents : Nat
  feeReceived : Bool
  deriving Repr, ToJson, FromJson
def optionalPublicationCosts (p : PublicationShipment) :=
  if p.item != .other && !p.publicDistributionSite then
    some (p.preparationAndProductionCents+p.handlingPrintingPostageAndOtherCents) else none
def publicationChargeRows (src : String) (p : PublicationShipment) : Plan Effect :=
  let c := optionalPublicationCosts p
  ⟨src,[directRow c.isSome "FTB may charge the publication fee. Include preparation, production and related costs." ++
      [clause c.isSome False (.cents (c.getD 0))],
    directRow p.publicDistributionSite "Public distribution site exclusion.",
    directRow (p.feeReceived && c.isSome) "Deposit under section 19605."]⟩
theorem public_site_excluded :
    optionalPublicationCosts ⟨.taxNews,true,400,500,false⟩ = none ∧
    optionalPublicationCosts ⟨.californiaPackageX,false,400,500,false⟩ = some 900 := by decide +kernel
end TaxLaw.StateProcedureLaw
