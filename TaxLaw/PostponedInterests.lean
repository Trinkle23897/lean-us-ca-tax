import TaxLaw.PropertyDeferralTests

namespace TaxLaw.IncomeDeductionsLaw
open Lean Postponement CodeConstructionLaw
open California (Date)

def localPartsRows (p : Program) (overridden : Bool × Bool) : List EstimateLine :=
  [taxUnless true overridden.1 (String.intercalate ", " ((citedParts p).take 2)),
   taxUnless true overridden.2 (String.intercalate ", " ((citedParts p).drop 2))]

structure HomeManufacture where
  hsc18007 : Bool
  built : Date
  realPropertyAffixedAndTaxed : Bool
  onClaimantsLand : Bool
  deriving Repr, ToJson, FromJson
def mobileClassRows (x : HomeManufacture) : List EstimateLine :=
  let ok := manufactured x.hsc18007 x.built
  [taxLine ok "Manufactured home.",
   taxLine (ok && x.realPropertyAffixedAndTaxed) "Include affixed home taxed as realty.",
   taxLine (ok && x.onClaimantsLand) "Include home on the claimant's land."]
def mobileClaimRows (x : Application) : List EstimateLine :=
  [postRequest .manufactured x,priorDefault .manufactured x,proofNotice .manufactured x]
def pledgeLine (x : Postponement.Proof) (kind : Pledge) : EstimateLine :=
  let needed := x.requiredByController.contains kind
  let posted := x.furnished.contains kind
  let interest := match kind with
    | .home => "Security interest in the manufactured home."
    | .termAssignment => "Assignment of the remaining term."
    | .ownedOrLeasedImprovements => "Security interest in improvements."
    | .perfectedAdditionalCollateral => "Perfected additional collateral."
  taxLine (needed && posted) interest ++ missingEstimate (needed && !posted) interest
def mobileCollateralRows (x : Postponement.Proof) : List EstimateLine :=
  [taxLine (hasSecurity true x) "Required security and consents furnished.",
   pledgeLine x .home,pledgeLine x .perfectedAdditionalCollateral,
   missingEstimate (!x.otherLegalOwnerAndAllJuniorLiensWrittenConsentDefaults) "Obtain legal owner and junior lienholder consents with default notices.",
   missingEstimate (!x.allCoownersAgreed) "All co-owners must agree."]
def mobileAdvanceRows (x : Application) : List EstimateLine :=
  let r := evaluate x
  let made := r.program == .manufactured && r.authorizedCents > 0
  [postPayment .manufactured x,
   taxLine (made && r.security == .recordedLien) "Secured tax lien and obligation on claimant-owned land.",
   taxLine (made && r.security == .manufacturedAgreement) "Security agreement where land belongs to another."]
def mobilePapers (x : Application) : List EstimateLine :=
  let d := needHomeDoc .manufactured x
  [d [.suppliedControllerForm,.penaltyOfPerjury],d (requiredFiling .ordinary),
   d [.certificateTitleHCD],d [.registrationHCD],d [.allAdditional]]
def chapterStartRows (day : Date) : List EstimateLine :=
  [taxLine (day.valid && day.stamp ≥ 20190701) "Chapter 3.3 operative."]

def possessionClaim (x : Application) : Option OccupancyRight :=
  match x.home with | .possession q => some q | _ => none
def possessedRows (x : Application) : List EstimateLine :=
  let q := possessionClaim x
  let covered := q.any right
  [taxLine q.isSome "Definitions for Chapter 3.5.",
   taxLine covered "Covered possessory interest.",
   taxLine (covered && x.qualifiedCaliforniaMainHomeAtRequiredDates && q.any (·.principalDwellingAffixed))
     "Principal dwelling affixed to possessed land.",
   installmentLine (covered && q.any (·.directlyLiableOrRequiredDirectPayment)) (ceiling x.bill x.home)]
def occupancyRows (x : Application) : List EstimateLine :=
  let q := possessionClaim x
  let term := q.any (fun t => right t && validTerm t && t.firstStart ≤ x.calendar.start)
  let home := q.any (·.principalDwellingAffixed) && x.qualifiedCaliforniaMainHomeAtRequiredDates && occupant x.applicant
  let senior := personal .possessory x.applicant
  [taxLine (term && home && senior) "Eligible claimant.",
   taxLine term "At least 45 years remaining measured from December 31 before initial postponement.",
   taxLine home "Principal occupancy at test date.",taxLine (q.isSome && senior) "Age or disability test met."]
def leaseClaimRows (x : Application) : List EstimateLine :=
  [postRequest .possessory x,proofNotice .possessory x ++
    needHomeDoc .possessory x [.mailElection,.certifiedInterestOrCopyWithCertifiedRecordedMemo],
   priorDefault .possessory x]
def leaseCollateralRows (x : Postponement.Proof) : List EstimateLine :=
  [taxLine (hasSecurity false x) "Required security and consents furnished.",
   pledgeLine x .termAssignment,pledgeLine x .ownedOrLeasedImprovements,pledgeLine x .perfectedAdditionalCollateral,
   missingEstimate (!(x.allCoholdersFeeOwnerAndContinuingPriorInterestsSigned &&
     x.grantorNoticeOfTerminatingOrDiminishingDefault)) "Obtain consents and default notice protection.",
   taxLine true "Include the fee owner and every holder of a prior recorded unterminated interest as grantors."]

structure PostponementPriority where
  application : Application
  recordedLocallyWithLegalDescriptionAndConsents : Bool
  lessThanParcel : Bool
  wholeRecord : Bool
  recorded : Date
  deriving Repr, ToJson, FromJson
def possessionAdvanceRows (x : PostponementPriority) : List EstimateLine :=
  let a := x.application
  let applicable := track a.home == .possessory
  let r := priorityDate x.recordedLocallyWithLegalDescriptionAndConsents x.lessThanParcel x.wholeRecord x.recorded
  [postPayment .possessory a,quarterDate (applicable && r.isSome) x.recorded ++
     missingEstimate (applicable && r.isNone) "Record the security, description, consent and any required whole-parcel reference with the county."]
def leasePapers (x : Application) : List EstimateLine :=
  let d := needHomeDoc .possessory x
  [d [.suppliedControllerForm,.penaltyOfPerjury],d [.status],d [.household],d [.dwelling],
   d [.countyAddressParcel],d [.countyAddressParcel],d [.allAdditional]]
def postRegisters (p : Program) (paid : Nat) : List EstimateLine :=
  let who := match p with
    | .manufactured => "legal owner and consenting parties"
    | .possessory => "fee owner and consenting parties"
    | _ => "cooperative corporation"
  [taxLine (paid > 0) ("Record names, addresses of claimant and " ++ who ++ ", and other required information.")]

def propertyPledge (mobile : Bool) : Postponement.Proof :=
  let items := types mobile
  ⟨items,items,true,true,true,true⟩
theorem consent_does_not_replace_collateral :
    hasSecurity false (propertyPledge false) = true ∧
    hasSecurity false {propertyPledge false with furnished := [.termAssignment]} = false ∧
    hasSecurity true {propertyPledge true with allCoownersAgreed := false} = false ∧
    priorityDate true true false ⟨2026,4,30⟩ = none := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
