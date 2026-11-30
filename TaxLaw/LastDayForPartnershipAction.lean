import TaxLaw.ReadingEveryParagraph
import TaxLaw.MovingAnAuditToThePartners
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

-- Input dates are legally effective dates. Statutory anniversary
-- periods are calendar months/years, with actual day counts for notices.
structure OpenByAgreement where
  agreedOn : Date
  through : Date
  deriving Repr,ToJson,FromJson

def usedExtension (last : Date) (both : OpenByAgreement) :=
  if both.agreedOn.valid && both.through.valid && both.agreedOn.stamp≤last.stamp
    then laterListing last both.through else last

structure YearForAudit where
  dueWithoutExtensions : Date
  filed : Option Date
  only6020b : Bool
  fraudIntent : Bool
  largeOmission6501e1AorC : Bool
  validAAR : Option Date
  information6501c8Minimum : Option Date
  listed6501c10Minimum : Option Date
  stillOpen6501c8Or10 : Bool
  section905cDifferentRule : Bool
  noticeProposed : Option Date
  completeModification : Option Date
  extraDays6225c7 : Nat
  chronologicalAgreements : List OpenByAgreement
  -- Nonoverlapping suspension days, including any statutory tails.
  proposalTollDays : Nat
  adjustmentTollDays : Nat
  deriving Repr,ToJson,FromJson

inductive LastDay where
 | unlimited | contingent | hasDate (endDay : Date) | refer
 deriving Repr,DecidableEq,ToJson

def displayLimit : LastDay → AuditOutcome
 | .unlimited => .forever
 | .contingent => .instruct "Still open pending required information. Recompute upon a curing event."
 | .hasDate d => .deadline (some d)
 | .refer => .dateOrTimeFactsNeeded

def allowedBefore (d : Date) : LastDay → Bool
 | .unlimited | .contingent => d.valid
 | .hasDate last => d.valid && d.stamp≤last.stamp
 | .refer => false

def anniversaryBase (x : YearForAudit) :=
   (x.filed.toList ++ x.validAAR.toList).foldl laterListing x.dueWithoutExtensions
def anniversary6235 (x : YearForAudit) :=
   Procedure.months (anniversaryBase x) (if x.largeOmission6501e1AorC then 72 else 36)
def open6235 (x : YearForAudit) :=
   x.filed.isNone || x.only6020b || x.fraudIntent
def windowFromModification (x : YearForAudit) :=
   x.completeModification.map (California.Statute.plusDays (270+x.extraDays6225c7))
def windowFromProposal (x : YearForAudit) :=
   x.noticeProposed.map (California.Statute.plusDays (330+x.extraDays6225c7))

def last6235 (proposalOnly : Bool) (x : YearForAudit) : LastDay :=
  let general := x.information6501c8Minimum.toList ++ x.listed6501c10Minimum.toList
  let required := [x.dueWithoutExtensions] ++ x.filed.toList ++ x.validAAR.toList ++ general
  let requisite := if proposalOnly then required else required ++ x.noticeProposed.toList ++ x.completeModification.toList
  if x.section905cDifferentRule || !requisite.all (·.valid) then .refer
  else if open6235 x then .unlimited
  else if x.stillOpen6501c8Or10 then .contingent
  else
    let special := if proposalOnly then [] else (windowFromModification x).toList ++ (windowFromProposal x).toList
    let ending := (general++special).foldl laterListing (anniversary6235 x)
    let pause := if proposalOnly then x.proposalTollDays else x.adjustmentTollDays
    .hasDate (x.chronologicalAgreements.foldl usedExtension (California.Statute.plusDays pause ending))

structure PartnershipNotice where
   window : YearForAudit
   currentFinal : Date
   eitherLastKnownAddress : Bool
   speedWaiver : Bool
   priorFinalAndPetitionForSameYear : Bool
   fraudMalfeasanceOrMaterialMisrepresentation : Bool
   rescissionWithConsent : Bool
   deriving Repr,ToJson,FromJson

def proposalValid (n : PartnershipNotice) :=
   n.window.noticeProposed.any (fun d => allowedBefore d (last6235 true n.window))
def minFinalDay (n : PartnershipNotice) := n.window.noticeProposed.map
   (California.Statute.plusDays (if n.speedWaiver then 0 else 270))
def duplicateFinal (n : PartnershipNotice) :=
   n.priorFinalAndPetitionForSameYear && !n.fraudMalfeasanceOrMaterialMisrepresentation
def mayMailFinal (n : PartnershipNotice) :=
   proposalValid n && !duplicateFinal n && allowedBefore n.currentFinal (last6235 false n.window) &&
      (minFinalDay n).any (·.stamp≤n.currentFinal.stamp)

theorem expired_agreement_ignored (e : OpenByAgreement) (d : Date)
    (late : d.stamp<e.agreedOn.stamp) :
    usedExtension d e=d := by simp [usedExtension,Nat.not_le.mpr late]

def nearLimit : YearForAudit :=
  ⟨⟨2026,3,15⟩,some ⟨2026,6,9⟩,false,false,false,none,none,none,false,false,
    some ⟨2029,6,8⟩,none,0,[],0,0⟩
def noticeNearLimit (day : Nat) : PartnershipNotice :=
   ⟨nearLimit,⟨2030,3,day⟩,true,false,false,false,false⟩

set_option maxRecDepth 12000 in
theorem proposal_clock_shorter :
    last6235 true nearLimit = .hasDate ⟨2029,6,9⟩ ∧
    last6235 false nearLimit = .hasDate ⟨2030,5,4⟩ ∧
    ¬mayMailFinal (noticeNearLimit 4) ∧ mayMailFinal (noticeNearLimit 5) := by decide +kernel
end TaxLaw.HouseholdCreditsLaw
