import TaxLaw.ReviewEvidence
import TaxLaw.ProductLossRelief
import TaxLaw.IndustrialAndSpecialUse
import TaxLaw.DeclaredWineCharacteristics
import TaxLaw.SiteAndBondAuthority

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open California (Date)
open DrinkTaxes (DamageClaim disaster expiry floods underAct)
open BusinessCreditsLaw (IndustrialSpirits BondedSite WineReview)

structure DamageFiling where
  claim : DamageClaim
  form5620SignedComplete : Bool
  amountsAndPriceDisclosed : Bool
  supportingRecordsAndOfficialStatements : Bool
  nonindemnityEvidence : Bool
  customsDutiesCents : Nat
  legalHolidays : List Date
  paymentReceived : Bool
  deriving Repr, ToJson, FromJson

def damageDeadline (q : DamageFiling) :=
  Returns.following (expiry q.claim) q.legalHolidays

def readableDamageFiling (q : DamageFiling) :=
  let x := q.claim
  q.form5620SignedComplete && q.amountsAndPriceDisclosed && q.supportingRecordsAndOfficialStatements &&
    q.nonindemnityEvidence && x.locationAndProofVerified && x.nominalDatesAndLegalStatusConfirmed &&
    x.lostUnmarketableOrCondemned.valid2025 && x.filed.valid && x.relatedStaffordDeclaration.all Date.valid &&
    x.filed.stamp ≥ x.lostUnmarketableOrCondemned.stamp && q.legalHolidays.all Date.valid &&
    q.customsDutiesCents ≤ x.taxPaidOrDeterminedAndDutyPaidCents

def disasterRefund (q : DamageFiling) : Option (Nat × Nat) := do
  let x := q.claim
  if x.tobaccoOrPapersOrTubesInsteadOfBeverage || !underAct x ||
      !x.removedAndHeldForSaleByClaimant || x.insuredOrIndemnifiedForTax then return (0,0)
  guard (readableDamageFiling q)
  let due ← damageDeadline q
  let sum := x.taxPaidOrDeterminedAndDutyPaidCents
  if x.filed.stamp > due.stamp || (!disaster x && sum < 25000) then return (0,0)
  return (sum-q.customsDutiesCents,q.customsDutiesCents)

def disasterFiling (q : DamageFiling) : List (Norm Effect) :=
  let x := q.claim
  let beverage := !x.tobaccoOrPapersOrTubesInsteadOfBeverage
  let federal := beverage && !x.puertoRicoManufacturedDrink
  let refund := disasterRefund q
  let (tax,duty) := refund.getD (0,0)
  let payable := tax+duty > 0
  let due := damageDeadline q
  [clause (!beverage) False (.reference "US:5708"),
   clause (beverage && x.puertoRicoManufacturedDrink) False (.duty "Direct Puerto Rican product tax claims to Puerto Rico."),
   clause federal False (.duty "File signed TTB Form 5620.8, damage and tax records, official statements and evidence of no indemnity."),
   clause (federal && q.customsDutiesCents > 0) False (.duty "Submit the customs duty claim separately to Customs."),
   clause (federal && due.isSome) False (.date (due.getD x.filed)),
   clause refund.isNone False (.missing "Completed form, amount and insurance evidence, damage and declaration dates."),
   clause refund.isSome False (.units "excise tax refundable without interest in cents" tax),
   clause refund.isSome False (.units "claimed customs duties in cents" duty),
   clause (payable && q.paymentReceived && x.officiallyCondemnedOrUnmarketableNotLost)
     x.alreadyDestroyedWithAcceptedSupervision (.duty "Comply with the Secretary's supervision requirement under section 5064(c).")]

def declaredLoss : DamageFiling := ⟨floods false true 24900,true,true,true,true,0,[],true⟩
def disasterEvidence : Rule := rule disasterFiling declaredLoss

theorem disaster_deadline_and_insurance :
    let x := declaredLoss
    damageDeadline x = some ⟨2025,9,22⟩ ∧
    disasterRefund {x with claim := {x.claim with filed := ⟨2025,9,22⟩}} = some (24900,0) ∧
    disasterRefund {x with claim := {x.claim with filed := ⟨2025,9,23⟩}} = some (0,0) ∧
    disasterRefund {x with claim := floods false false 24900} = some (0,0) ∧
    disasterRefund {x with claim := {x.claim with insuredOrIndemnifiedForTax := true}} = some (0,0) ∧
    disasterRefund {x with nonindemnityEvidence := false} = none := by decide +kernel

structure HistoricSite where
  site : BondedSite
  qualifiedFrom : Date
  qualifiedThrough : Date
  securityFinding : Option Bool
  approvalGranted : Bool
  deriving Repr, ToJson, FromJson

def priorSitePermission (x : HistoricSite) : Option Bool := do
  guard (x.qualifiedFrom.valid && x.qualifiedThrough.valid && x.qualifiedFrom.stamp ≤ x.qualifiedThrough.stamp)
  if x.site.role != .dsp || x.qualifiedFrom.stamp > 19590630 || x.qualifiedThrough.stamp < 19590630 then return false
  x.securityFinding

def historicPermission (x : HistoricSite) : List (Norm Effect) :=
  let permitted := priorSitePermission x
  let granted := permitted == some true && x.approvalGranted
  [clause True False (.date ⟨1959,6,30⟩),
   clause permitted.isNone False (.missing "Dates of prior qualification and the Secretary's finding of adequate security."),
   clause (permitted == some true) False (.right "Secretary may approve the premises and method under section 5178(a)(1)(C)."),
   clause permitted.isSome False (.finding "Historic-establishment exception approved" granted),
   clause granted False (.reference "US:5171")]

def grandfatherSite : HistoricSite :=
  ⟨BusinessCreditsLaw.usSecurity,⟨1959,6,30⟩,⟨1959,7,1⟩,some true,false⟩
def priorQualifications : Rule := rule historicPermission grandfatherSite

theorem prior_date_security_and_discretion :
    priorSitePermission grandfatherSite = some true ∧
    priorSitePermission {grandfatherSite with qualifiedFrom := ⟨1959,7,1⟩} = some false ∧
    priorSitePermission {grandfatherSite with securityFinding := none} = none ∧
    ((historicPermission grandfatherSite).map judge).contains
      (.enacted (.finding "Historic-establishment exception approved" false)) := by decide +kernel

inductive PermitCategory where
  | taxFree | speciallyDenatured | recovery
  deriving DecidableEq, Repr, ToJson, FromJson
inductive PermitStatus where
  | pending | active | suspended | surrendered | expired | revoked (day : Date)
  deriving DecidableEq, Repr, ToJson, FromJson

structure PermitReview where
  record : IndustrialSpirits
  kind : PermitCategory
  status : PermitStatus
  asOf : Date
  lastAuthorizedActOrIssue : Date
  noticeServed : Bool
  unusedInTransitOrOnPremises : Bool
  deriving Repr, ToJson, FromJson

def permitFindings (q : PermitReview) : Option (Bool × Bool) := do
  guard (q.asOf.valid && q.lastAuthorizedActOrIssue.valid && q.lastAuthorizedActOrIssue.stamp ≤ q.asOf.stamp)
  if let .revoked day := q.status then
    guard (day.valid && q.lastAuthorizedActOrIssue.stamp ≤ day.stamp && day.stamp ≤ q.asOf.stamp)
  let x := q.record
  let active := q.status == .active
  let inactive := (Procedure.months q.lastAuthorizedActOrIssue 24).stamp < q.asOf.stamp
  let screened := BusinessCreditsLaw.industrialTerms {x with
    applying := q.status == .pending
    removal := {x.removal with effectivePermitWhenRequired := active}
    expiredSurrenderedSuspendedOrRevoked := !active
    heard := x.heard && q.noticeServed
    unauthorizedExemption := x.unauthorizedExemption && q.kind == .taxFree
    needNoLongerWarranted := x.needNoLongerWarranted && q.kind != .recovery
    unauthorizedArticle := x.unauthorizedArticle && q.kind == .speciallyDenatured
    monthsInactive := if inactive then 25 else 0}
  return (screened.mayRefuse,screened.mayRevoke)

def dispositionLastDay (q : PermitReview) : Option Date :=
  match q.status with
  | .revoked d => if (permitFindings q).isSome then some (California.Statute.plusDays 60 d) else none
  | _ => none

def permitAndDisposition (q : PermitReview) : List (Norm Effect) :=
  let found := permitFindings q
  let (deny,suspend) := found.getD (false,false)
  let ended := q.status != .active && q.status != .pending
  let last := dispositionLastDay q
  let held := q.unusedInTransitOrOnPremises
  [clause True False (.duty "Treasury regulates issuance, denial, suspension, revocation and disposition of unused spirits."),
   clause found.isNone False (.missing "Valid permit history and assessment date."),
   clause deny False (.right "Secretary may deny the application after notice and opportunity for hearing."),
   clause suspend False (.right "Secretary may suspend or revoke after notice and hearing. Apply 27 CFR part 71."),
   clause (found.isSome && q.status == .active) False (.duty "Post effective permit for inspection."),
   clause (found.isSome && ended && held) False (.duty "Account for unused inventory under the applicable disposition rules."),
   clause (held && last.isSome) False (.date (last.getD q.asOf)),
   clause (held && last.any (fun d => q.asOf.stamp ≤ d.stamp)) False (.right "Possession solely for disposition for 60 days after revocation."),
   clause (held && last.any (fun d => d.stamp < q.asOf.stamp)) False (.finding "Remaining inventory subject to seizure and forfeiture" true)]

def secondAnniversary : PermitReview :=
  ⟨BusinessCreditsLaw.facilityPermit,.taxFree,.active,⟨2025,6,30⟩,⟨2023,6,30⟩,true,false⟩
def industrialPermit : Rule := rule permitAndDisposition secondAnniversary

theorem anniversary_notice_and_unused_inventory :
    let next := {secondAnniversary with asOf := ⟨2025,7,1⟩}
    permitFindings secondAnniversary = some (false,false) ∧
    permitFindings next = some (false,true) ∧
    permitFindings {next with noticeServed := false} = some (false,false) ∧
    dispositionLastDay {next with status := .revoked ⟨2025,7,1⟩} = some ⟨2025,8,30⟩ ∧
    dispositionLastDay {next with status := .suspended} = none := by decide +kernel

inductive CommercialStandard where
  | absent | prohibited | newUnapproved | designatedLimit (observed maximum : Nat)
  | listedWithoutNumericLimit | individualApproval
  deriving DecidableEq, Repr, ToJson, FromJson

structure CellarEvidence where
  wine : WineReview
  withinEnumeratedCategories : Bool
  customaryDomesticUse : Bool
  commerciallyAcceptable : Option Bool
  governingRule : CommercialStandard
  allOtherConditionsMet : Bool
  deriving Repr, ToJson, FromJson

def permittedCellar (q : CellarEvidence) : Option Bool := do
  if !q.allOtherConditionsMet then return false
  if q.wine.post2004Imported then return (BusinessCreditsLaw.appraiseWine q.wine).treatment
  match q.governingRule with
  | .absent => if q.customaryDomesticUse then return true else none
  | .prohibited | .newUnapproved => return false
  | .designatedLimit actual maxAllowed => return actual ≤ maxAllowed
  | .listedWithoutNumericLimit | .individualApproval => return true

def cellarDetermination (q : CellarEvidence) : List (Norm Effect) :=
  let eligible := permittedCellar q
  let assessed := eligible.bind fun proper =>
    BusinessCreditsLaw.wineReviewResult {q.wine with appraisal := {q.wine.appraisal with cellarProper := proper}}
  [clause (q.withinEnumeratedCategories && q.commerciallyAcceptable == some false) False
     (.right "Treasury may limit this method or material to the extent commercially unacceptable."),
   clause (assessed.isNone || (q.withinEnumeratedCategories && q.commerciallyAcceptable.isNone)) False
     (.missing "Applicable commercial finding, regulatory limitations, approval and wine record."),
   clause (!q.wine.post2004Imported && q.governingRule == .newUnapproved) False
     (.duty "Obtain the required regulatory approval under 27 CFR 24.249 or 24.250."),
   clause assessed.isSome False (.finding "Proper cellar treatment" (eligible == some true && assessed.any (·.treatment))),
   clause assessed.isSome False (.finding "Standard under the wine classification rules" (eligible == some true && assessed.any (·.standard)))]

def customaryTreatment : CellarEvidence :=
  ⟨BusinessCreditsLaw.priorWineLabel,true,true,some true,.absent,true⟩
def commercialStandard : Rule := rule cellarDetermination customaryTreatment

theorem regulation_limits_customary_treatment :
    permittedCellar customaryTreatment = some true ∧
    permittedCellar {customaryTreatment with governingRule := .prohibited} = some false ∧
    permittedCellar {customaryTreatment with governingRule := .designatedLimit 25 25} = some true ∧
    permittedCellar {customaryTreatment with governingRule := .designatedLimit 26 25} = some false ∧
    permittedCellar {customaryTreatment with commerciallyAcceptable := none, customaryDomesticUse := false} = none :=
  by decide +kernel
end TaxLaw.ReviewCorporate
