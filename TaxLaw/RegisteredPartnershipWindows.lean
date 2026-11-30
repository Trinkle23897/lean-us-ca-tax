import TaxLaw.IncomeLimitationConsents
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
open Procedure (months)

structure RegistrationStatus where
  taxYearEnds : Date
  interestOfferedOn : Option Date
  secRegistrationRequired : Bool
  investorProtectionReportingFrom : Option Date
  governedBySubchapterK : Bool
  regulationAllocatesToPartnership : Bool
  directKItem : Bool
  affectedByKItem : Bool
  deriving Repr, ToJson, FromJson
def byRegistrationYear (q : RegistrationStatus) (d : Date) :=
   d.valid && q.taxYearEnds.valid && d.stamp ≤ q.taxYearEnds.stamp
def secOffering (q : RegistrationStatus) := q.secRegistrationRequired && q.interestOfferedOn.any (byRegistrationYear q)
def secReporting (q : RegistrationStatus) := q.investorProtectionReportingFrom.any (byRegistrationYear q)
def qualifiesKItem (q : RegistrationStatus) := q.governedBySubchapterK && q.regulationAllocatesToPartnership
def registeredItem (q : RegistrationStatus) :=
  (secOffering q || secReporting q) && qualifiesKItem q && (q.directKItem || q.affectedByKItem)
structure PartnershipWaiver where
  made : Date
  expires : Date
  under6501c4 : Bool
  coversThePartnershipItem : Bool
  byGeneralPartner : Bool
  ftbNotifiedOtherwise : Bool
  writtenAuthority : Bool
  deriving Repr, ToJson, FromJson
def capablePartner (c : PartnershipWaiver) := c.byGeneralPartner && !c.ftbNotifiedOtherwise
def consentForPartners (c : PartnershipWaiver) :=
   c.under6501c4 && c.coversThePartnershipItem && (capablePartner c || c.writtenAuthority) &&
    c.made.valid && c.expires.valid && c.made.stamp ≤ c.expires.stamp
structure RegisteredPartnership where
  clock : IncomeClaimClock
  registration : RegistrationStatus
  amountAttributableToItem : Nat
  filingDayPrescribed : Date
  dueWithExtensions : Date
  actualFiling : Option Date
  nameOnReturn : Bool
  addressOnReturn : Bool
  missingInformationSuppliedAsPrescribed : Option Date
  waiver : Option PartnershipWaiver
  laterOrdinaryRefundLimit19308 : Option Date
  otherAssessmentLimits : List Date
  deriving Repr, ToJson, FromJson
def subjectToRegisteredPeriods (q : RegisteredPartnership) :=
  let part := q.clock.returnAccount.part
  (part == 10 || part == 11) && registeredItem q.registration && q.amountAttributableToItem > 0
def missingPartner (q : RegisteredPartnership) := !q.nameOnReturn || !q.addressOnReturn
def partnerAssessmentYears (q : RegisteredPartnership) : Option Date := do
  let d ← q.actualFiling
  guard (d.valid && q.filingDayPrescribed.valid)
  return months (Remedy.laterDate q.filingDayPrescribed d) 60
def nameAndAddressYear (q : RegisteredPartnership) : Option Date := do
  let d ← q.missingInformationSuppliedAsPrescribed
  guard (missingPartner q && d.valid)
  return months d 12
def registeredAssessmentEnd (q : RegisteredPartnership) : Option Date := do
  guard (subjectToRegisteredPeriods q && q.otherAssessmentLimits.all Date.valid)
  let first ← partnerAssessmentYears q
  let second := nameAndAddressYear q
  guard (!missingPartner q || second.isSome)
  let latest := q.otherAssessmentLimits.foldl Remedy.laterDate (Remedy.withConsent first second)
  withClosures latest q.clock.qualifyingClosures
def partnerRefundYear (q : RegisteredPartnership) := claimAnniversary q.clock q.dueWithExtensions 60
def partnershipRefundConsent (q : RegisteredPartnership) : Option Date := do
  let w ← q.waiver
  guard (consentForPartners w && w.made.stamp < (months q.dueWithExtensions 60).stamp &&
     w.made.stamp ≤ q.clock.eventDate.stamp)
  return claimAnniversary q.clock w.expires 6
def registeredRefundEnd (q : RegisteredPartnership) : Option Date := do
  guard (subjectToRegisteredPeriods q && q.filingDayPrescribed.valid && q.dueWithExtensions.valid &&
    q.filingDayPrescribed.stamp ≤ q.dueWithExtensions.stamp && q.laterOrdinaryRefundLimit19308.all Date.valid)
  let normal ← incomeOrdinaryEnd q.clock
  let a := Remedy.withConsent normal q.laterOrdinaryRefundLimit19308
  let b := Remedy.withConsent (partnerRefundYear q) (partnershipRefundConsent q)
  withClosures (Remedy.laterDate a b) q.clock.qualifyingClosures
def registeredPeriodRows (src : String) (q : RegisteredPartnership) : Plan Effect :=
  let p := q.registration
  let subject := subjectToRegisteredPeriods q
  let general := q.waiver.any capablePartner
  let authorized := q.waiver.any (·.writtenAuthority)
  let d := registeredAssessmentEnd q
  let last := registeredRefundEnd q
  let consent := partnershipRefundConsent q
  let filed := taxpayerClaimEvent q.clock && withinIncomeTerm q.clock last
  let deadline (date : Option Date) := clause (subject && date.isSome) False
    (Effect.deadline (date.getD q.clock.eventDate))
  let rows := if src == "19063" then
    [[clause subject False (.instruction "Do not let the assessment period for the partnership item expire before the later statutory floor."),
      deadline d,clause (subject && d.isNone) False (.review "Check whether the return and any missing information were filed. The assessment floor may remain open.")],
     [clause subject False (.instruction "Five years from the later of actual filing and prescribed filing of the partnership return."),
      deadline (partnerAssessmentYears q)],
     [clause (subject && missingPartner q) False (.instruction "Missing name or address extends the floor to one year after furnishing information to FTB as prescribed."),
      deadline (nameAndAddressYear q)],
     directRow (qualifiesKItem p && (p.directKItem || p.affectedByKItem)) "Direct and affected items qualify to the specified extent.",
     directRow (qualifiesKItem p) "Subchapter K requires the item and FTB regulations allocate determination to the partnership.",
     directRow (qualifiesKItem p && p.affectedByKItem) "Other items qualify to the extent affected by the qualifying partnership item.",
     directRow (q.waiver.any consentForPartners) "Authorized consent to an IRC §6501(c)(4) extension for partnership items on another person's behalf.",
     directRow general "General partner may consent except to the extent FTB is notified otherwise.",
     directRow authorized "Any person with written authority from the partnership may consent.",
     directRow (secOffering p || secReporting p) "Federally registered partnership in the relevant taxable year.",
     directRow (secOffering p) "Interests offered during or before the year in an offering requiring SEC registration.",
     directRow (secReporting p) "Subject during or before the year to investor-protective annual SEC reporting requirements."]
    else
    [[clause subject False (.instruction "For the item-attributable portion the claim period expires no earlier than the later statutory date."),
      deadline last,clause filed False (.cents (min (preservedPortion q.clock) q.amountAttributableToItem))],
     [clause subject False (.instruction "Allow five years from the partnership due date including extensions."),
      deadline (if q.dueWithExtensions.valid then some (partnerRefundYear q) else none)],
     [clause (subject && consent.isSome) False (.instruction "A timely §6501(c)(4) agreement adds a floor six months after its expiration."),
      deadline consent],
     directRow subject "The credit or refund may exceed the tax paid in the usual §19306 or §19308 period.",
     directRow (registeredItem p) "Apply the §19063 partnership-item and registered-partnership definitions."]
  ⟨src,rows⟩
def partnershipPeriods : RegisteredPartnership :=
  let c := {extendedClaimClock with disability := ReturnsAndCollectionLaw.activeHistory,eventDate := ⟨2032,4,2⟩}
  ⟨c,⟨⟨2025,12,31⟩,some ⟨2023,1,2⟩,true,none,true,true,false,true⟩,850,
    ⟨2026,3,16⟩,⟨2026,9,15⟩,some ⟨2026,9,11⟩,false,true,some ⟨2031,12,31⟩,
    some ⟨⟨2031,9,14⟩,⟨2032,3,31⟩,true,true,true,false,false⟩,none,[]⟩
theorem assessment_and_claim_have_different_floors :
   let q := partnershipPeriods
   registeredAssessmentEnd q = some ⟨2032,12,31⟩ ∧
   registeredAssessmentEnd {q with missingInformationSuppliedAsPrescribed := none} = none ∧
   registeredRefundEnd q = some ⟨2032,9,30⟩ ∧
   registeredRefundEnd {q with waiver := q.waiver.map (fun c => {c with made := ⟨2031,9,15⟩})} =
      some ⟨2031,9,15⟩ ∧
   !subjectToRegisteredPeriods {q with registration := {q.registration with secRegistrationRequired := false}} :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
