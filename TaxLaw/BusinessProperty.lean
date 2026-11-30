import TaxLaw.EscapeDates
namespace TaxLaw.EscapeRoll
open SourceReading Procedure Merchants Lean
structure Statement where
  taxablePersonalCostExcludingSpecifiedHomesCents : Nat
  requestedOfPropertyOwner : Bool
  filingDate : Option Date
  legallyByFive : Bool
  unreportedTangibleAssessmentDollars : Nat
  affidavitSeparatelyRequiredAndNotMade : Bool
  timelyWrittenApplication : Bool
  beyondControlReasonableCauseCareWithoutWillfulNeglectAccepted : Bool
  reliefOrdered : Bool
  ordinaryNoExtensionAndDeemedDatesConfirmed : Bool
  deriving ToJson,FromJson,Repr
def mustFile (x : Statement) :=
 x.requestedOfPropertyOwner || x.taxablePersonalCostExcludingSpecifiedHomesCents≥10000000
def byLimit (x : Statement) (d : Nat) :=
 x.filingDate.any (fun f => f.stamp<d || (f.stamp==d && x.legallyByFive))
def filingDefault (x : Statement) := mustFile x && !byLimit x 20250507
def abatable (x : Statement) := filingDefault x && x.timelyWrittenApplication &&
 x.beyondControlReasonableCauseCareWithoutWillfulNeglectAccepted
def penalize (x : Statement) :=
 (filingDefault x && !(abatable x && x.reliefOrdered)) || x.affidavitSeparatelyRequiredAndNotMade
structure Due where
  mustSubmit : Bool
  afterDeadline : Bool
  filingDefault : Bool
  mayAbateForFiling : Bool
  assessmentAddedCents : Nat
  deriving Repr,DecidableEq,ToJson
def filed (x : Statement) : Except String Due :=
 if !x.ordinaryNoExtensionAndDeemedDatesConfirmed ||
    x.filingDate.any (fun d => !d.valid || d.stamp<20250101) ||
    (x.reliefOrdered && !abatable x) then
    .error "Review actual and deemed dates, county calendar, sector rules, eligibility and board decision."
 else .ok ⟨mustFile x,mustFile x && !byLimit x 20250401,filingDefault x,abatable x,
       if penalize x then 10*x.unreportedTangibleAssessmentDollars else 0⟩
theorem discretionary_not_automatic (x : Statement) (h : filingDefault x) (r : x.reliefOrdered=false) :
 penalize x := by simp [penalize,h,r]
theorem no_cost_minimum_for_request (x : Statement) (h : x.requestedOfPropertyOwner) : mustFile x := by simp [mustFile,h]
def nearLimit (d : Nat) (ordered : Bool) : Statement :=
 ⟨10000000,false,some ⟨2025,5,d⟩,true,65000,false,true,true,ordered,true⟩
theorem between_dates : filed (nearLimit 7 false) = .ok ⟨true,true,false,false,0⟩ := rfl
-- BOE Property Tax Rule 192(c) and example 2 round the product before splitting the pool.
def allowableCount (fourYearRequiredTotal : Nat) := (3*fourYearRequiredTotal+8)/16
theorem audit_floor (n proposed : Nat) : allowableCount n ≤ proposed ↔ 3*n≤16*proposed+7 := by
 unfold allowableCount; omega
example : allowableCount 61 = 11 ∧ allowableCount 8 = 2 := ⟨rfl,rfl⟩
def retentionMet (yearFor firstAffidavitLastGrant current : Nat) (special retrievableTrueImage : Bool) :=
 retrievableTrueImage || (if special then firstAffidavitLastGrant else yearFor) + 6 ≤ current
def filing : Article "CA:441" :=
  ⟨onFacts filed⟩
def otherMethods : Article "CA:441.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (authorizedAttachmentsAndSignedCopy,authenticatedElectronic,materiallySimilarSigned) := q
    authorizedAttachmentsAndSignedCopy || authenticatedElectronic || materiallySimilarSigned)⟩
def lessor : Article "CA:442" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (nominalPurchaseLease,educationalExemptionXIIIdOrE) := q
    (nominalPurchaseLease && !educationalExemptionXIIIdOrE,nominalPurchaseLease && educationalExemptionXIIIdOrE))⟩
def requiredSitus : Article "CA:443" :=
  ⟨onFacts (fun q : String × String × String =>
    let (whereTaxable,filingCounty,cityOrRevenueDistrict) := q
    (whereTaxable,if whereTaxable==filingCounty then some cityOrRevenueDistrict else none))⟩
def duplicate : Article "CA:443.1" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (timelyInDuplicate,requestedCategoryValues,year) := q
    if timelyInDuplicate && requestedCategoryValues then some (California.Date.mk year 7 15) else none)⟩
def cost : Article "CA:445" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (requested,known,obtainableFromRecords) := q
    requested && (known || obtainableFromRecords))⟩
def snapshot : Article "CA:448" :=
  ⟨CivicProperty.institution "All statement information as of 12:01 a.m. on lien date."⟩
def protectedInfo : Article "CA:451" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (requestedOrInStatement,section408Exception) := q
    requestedOrInStatement && !section408Exception)⟩
def forms : Article "CA:452" :=
  ⟨onFacts (fun year : Nat => (California.Date.mk (year-1) 8 31, "Use BOE-approved statement forms and assessment questions only."))⟩
def lateCharge : Article "CA:463" :=
  ⟨onFacts filed⟩
def treasury : Article "CA:464" :=
  ⟨CivicProperty.institution "Remit §463 recoveries to the county treasury."⟩
def sixYears : Article "CA:465" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Bool × Bool =>
    let (taxYear,lastGranted,currentLienYear,firstSpecialAffidavit,savedRetrievable) := q
    retentionMet taxYear lastGranted currentLienYear firstSpecialAffidavit savedRetrievable)⟩
def minimumAudits : Article "CA:469" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (eligibleHistoricalFourYearCount,approvedCurrentMinimum) := q
    (allowableCount eligibleHistoricalFourYearCount,2*approvedCurrentMinimum))⟩
def books : Article "CA:470" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (requestedOfLocalSubject,written,electronicOrDigitized) := q
    (requestedOfLocalSubject,requestedOfLocalSubject && written,
       requestedOfLocalSubject && written && electronicOrDigitized))⟩
end TaxLaw.EscapeRoll
