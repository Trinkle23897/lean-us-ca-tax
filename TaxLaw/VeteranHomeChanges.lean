import TaxLaw.VeteranClaimPeriod
import TaxLaw.ContinuousClaim
import TaxLaw.EscapeValue

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ParcelClaims
open California (Date)

namespace StartFormat
deriving instance Repr, ToJson, FromJson for JointCondition.Begins
end StartFormat

def establishedOn (cause : JointCondition.Begins) (verified : Bool) : Option (Nat × Date) := do
  let day ← JointCondition.eligibilityDate verified cause
  let paragraph := match cause with
    | .rating _ => 1
    | .buyer bought _ => if day == bought then 2 else 3
    | .inOwnedHome _ => 3
    | .survivorOfServiceConnectedDeath _ => 4
  return (paragraph,day)

structure ContinuingVeteran where
  start : JointCondition.Begins
  conditionsForEventAndLimitationsVerified : Bool
  previousGrant : Bool
  changedTitle : Bool
  transferToIneligible : Option Date
  vacated : Option Date
  use : Realty.Occupation
  livedThereImmediatelyBeforeConfinement : Bool
  convertedToNonDwelling : Bool
  disabilityEnded : Bool
  survivingSpouseRemarried : Bool
  deriving Repr, ToJson, FromJson
namespace ContinuingVeteran
def kind (c : ContinuingVeteran) :=
  match c.use with
  | .careFacility .. => 8
  | .damaged .. => 9
  | .destroyed .. => 10
  | _ => 0
def occupied (c : ContinuingVeteran) :=
  JointCondition.present279 c.livedThereImmediatelyBeforeConfinement c.use
def holds (c : ContinuingVeteran) :=
  c.previousGrant && !(c.changedTitle || c.transferToIneligible.isSome) && c.occupied &&
    !c.convertedToNonDwelling && !c.disabilityEnded && !c.survivingSpouseRemarried
def dateFor (c : ContinuingVeteran) (n : Nat) :=
  let e := establishedOn c.start c.conditionsForEventAndLimitationsVerified
  let (basis,date) := e.getD (0,⟨0,1,1⟩)
  quarterDate (e.isSome && (n==0 || n==basis)) date ++
    missingEstimate (n==0 && e.isNone) "Check event, dates, entitlement and limitations period."
def rows (c : ContinuingVeteran) : List EstimateLine :=
  [c.dateFor 0,c.dateFor 1,c.dateFor 2,c.dateFor 3,c.dateFor 4,
   taxLine c.holds "Continue prior disabled veteran award.",
   metTest (c.changedTitle || c.transferToIneligible.isSome),metTest (!c.occupied),
   metTest (c.kind==8 && c.occupied),
   metTest (c.kind==9 && c.occupied) ++ taxLine (c.kind==10 && !c.occupied)
     "Relief resumes on replacement and occupancy if otherwise eligible.",
   metTest (c.kind==10 && c.occupied),metTest c.convertedToNonDwelling,
   metTest c.disabilityEnded,metTest c.survivingSpouseRemarried,
   taxLine c.previousGrant "County verifies eligibility and maintains audit and monitoring controls."]
def ceaseRows (c : ContinuingVeteran) : List EstimateLine :=
  let residencyEnded := if c.occupied then none else c.vacated
  let first := JointCondition.termination c.previousGrant c.transferToIneligible residencyEnded
  let datesOk := c.transferToIneligible.all Date.valid && residencyEnded.all Date.valid
  let applicable := first.isSome && datesOk
  let d := first.getD ⟨0,1,1⟩
  [quarterDate (applicable && c.transferToIneligible == first) d,
   quarterDate (applicable && residencyEnded == first) d,
   taxLine applicable "Terminate award and make §531.1 escape assessment." ++
      missingEstimate (!datesOk) "Check the effective dates of cessation."]
end ContinuingVeteran

structure ErroneousAward where
  previousGrant : Bool
  suspectedError : Bool
  propertyIneligible : Bool
  escapedExemptValue : Nat
  escapePermitted : Bool
  assessorError : Bool
  knowingMisinformation : Bool
  lateNotification : Bool
  currentBeforeCompletionAndPublication : Bool
  lienYear : Nat
  transferredToDistinctBonaFidePurchaserForValue : Option Date
  deriving Repr, ToJson, FromJson
namespace ErroneousAward
def purchaserProtection (c : ErroneousAward) :=
  c.transferredToDistinctBonaFidePurchaserForValue.any (fun d =>
    PositionOnRoll.inWindow d ⟨c.lienYear,1,1⟩ ⟨c.lienYear,7,1⟩)
def additions (c : ErroneousAward) :=
  let tax := c.previousGrant && c.escapedExemptValue>0 && c.escapePermitted &&
    c.transferredToDistinctBonaFidePurchaserForValue.all Date.valid
  let charges := EscapeRoll.charges (.errorClaim c.assessorError c.knowingMisinformation true
    c.lateNotification c.purchaserProtection) c.currentBeforeCompletionAndPublication
  (tax,tax && charges.addInterest,tax && charges.penaltyOnValuePercent>0)
def rows (c : ErroneousAward) : List EstimateLine :=
  let (tax,interest,penalty) := c.additions
  [taxLine (c.previousGrant && c.propertyIneligible) "Claimant must notify assessor.",
   taxLine c.suspectedError "Assessor must redetermine eligibility." ++
     taxLine (c.previousGrant && c.propertyIneligible) "Cancel award immediately on determination.",
   baseLine tax c.escapedExemptValue ++ taxLine interest "Assess §506 interest." ++
     taxLine penalty "§504 additional assessed value." ++ fractionLine penalty c.escapedExemptValue 4 ++
     taxLine (tax && c.transferredToDistinctBonaFidePurchaserForValue.any (fun d =>
        (⟨c.lienYear,7,1⟩ : Date).stamp < d.stamp)) "Levy under §531.2."]
end ErroneousAward

def shelteredVeteran : ContinuingVeteran :=
  ⟨.buyer ⟨2025,1,30⟩ ⟨2025,4,30⟩,true,true,false,none,some ⟨2025,6,1⟩,
    .destroyed true true true true,false,false,false,false⟩
-- §279(b)(2)(A) omits the ordinary homeowner's intent-to-return test.
theorem veteran_care_absence (intent : Bool) :
    ({ shelteredVeteran with
         livedThereImmediatelyBeforeConfinement := true,
         use := .careFacility true true intent false } : ContinuingVeteran).holds = true := rfl

def julyBuyer (day : Nat) : ErroneousAward :=
  ⟨true,true,true,175298,true,false,false,true,false,2025,some ⟨2025,7,day⟩⟩
theorem bona_fide_transfer_date :
    (julyBuyer 1).additions=(true,false,false) ∧
    (julyBuyer 2).additions=(true,true,true) ∧
    ({julyBuyer 2 with currentBeforeCompletionAndPublication:=true} : ErroneousAward).additions=(true,true,false) := by decide
set_option maxRecDepth 12000 in
theorem occupancy_within_ninety :
    establishedOn shelteredVeteran.start true=some (2,⟨2025,1,30⟩) ∧
    establishedOn (.buyer ⟨2025,1,30⟩ ⟨2025,5,1⟩) true=some (3,⟨2025,5,1⟩) ∧
    establishedOn (.buyer ⟨2025,5,1⟩ ⟨2025,1,30⟩) true=none := by decide

end TaxLaw.IncomeDeductionsLaw
