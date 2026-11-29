import TaxLaw.VeteranAllowance
import TaxLaw.EscapeDates
namespace TaxLaw.RealLaw
open Lean
open California (Date)
-- Eligibility, assessor error, knowledge and value paid by an unrelated
-- purchaser are findings. Dates are those of a single parcel and sale.
structure Escape where
  indicatedError : Bool
  foundImproperValue : Nat
  assessorError : Bool
  knowinglyFalseSubmission : Bool
  failedTimelyNotification : Bool
  beforeOriginalCompletionAndPublication : Bool
  saleToOtherBonaFidePurchaser : Option Date
  deriving Repr,ToJson,FromJson
def protectedDate (x : Escape) := x.saleToOtherBonaFidePurchaser.any
  (fun d => 20250101 ≤ d.stamp && d.stamp ≤ 20250701)
def protectsCharges (x : Escape) : Prop :=
  ∃ d, x.saleToOtherBonaFidePurchaser = some d ∧ 20250101 ≤ d.stamp ∧ d.stamp ≤ 20250701
theorem through_july_first (x : Escape) : protectedDate x ↔ protectsCharges x := by
  unfold protectedDate protectsCharges
  cases x.saleToOtherBonaFidePurchaser <;> simp
def escapeCause (x : Escape) :=
  EscapeRoll.Cause.errorClaim x.assessorError x.knowinglyFalseSubmission true
        x.failedTimelyNotification (protectedDate x)
structure Correction where
  investigate : Bool
  wronglyExemptValueDollars : Nat
  penaltyValueCents : Nat
  addInterest : Bool
  deriving Repr,DecidableEq,ToJson
def newAssessment (x : Escape) :=
  let act := EscapeRoll.charges (escapeCause x) x.beforeOriginalCompletionAndPublication
  let n := x.foundImproperValue
  Correction.mk (x.indicatedError || n > 0) n (n*act.penaltyOnValuePercent) (act.addInterest && n > 0)
def recalculated (x : Escape) :=
  if x.saleToOtherBonaFidePurchaser.all Date.valid then some (newAssessment x) else none
def noticeOrKnowledge (x : Escape) := x.knowinglyFalseSubmission || x.failedTimelyNotification
def Reassessed (x : Escape) (c : Correction) :=
  let v := x.foundImproperValue
  let charge := ¬ protectsCharges x ∧ !x.beforeOriginalCompletionAndPublication ∧ noticeOrKnowledge x
  (c.investigate = true ↔ x.indicatedError ∨ 0 < v) ∧ c.wronglyExemptValueDollars = v ∧
  (c.addInterest = true ↔ v > 0 ∧ ¬x.assessorError ∧ ¬ protectsCharges x) ∧
  (charge → c.penaltyValueCents = 25*v) ∧ (¬charge → c.penaltyValueCents = 0)
theorem separate_charges (x : Escape) (v : Correction) :
    recalculated x = some v ↔ x.saleToOtherBonaFidePurchaser.all Date.valid ∧ Reassessed x v := by
  unfold recalculated
  by_cases h : x.saleToOtherBonaFidePurchaser.all Date.valid
  · cases v
    simp only [h,↓reduceIte,Option.some.injEq,true_and,Reassessed,
       newAssessment,escapeCause,EscapeRoll.charges,Correction.mk.injEq,
       ←through_july_first,noticeOrKnowledge]
    cases protectedDate x <;> cases x.beforeOriginalCompletionAndPublication <;> simp <;> grind
  · simp [h]
-- In the following §531.2(a) question the special unrecorded-change
-- rule in (b) has been ruled out. A county proration under (c) changes
-- the treatment of the current owner's share.
inductive Place where
  | noDirectionUnder531point2a | unsecuredFormerNoLien | previousUnsecuredCurrentSecured
  deriving DecidableEq,ToJson,Repr
structure RealLien where
  bonaFideForValue : Bool
  purchaseNotEncumbrance : Bool
  event : Date
  assessmentAndRollEntry : Date
  prorateByCountyOrder : Bool
  deriving Repr,ToJson,FromJson
def listing (x : RealLien) : Option Place :=
  if !x.event.valid || !x.assessmentAndRollEntry.valid then none else
  if EscapeRoll.unsecured (x.event.stamp > 20250701) false
       (x.event.stamp < x.assessmentAndRollEntry.stamp) x.bonaFideForValue then
    some (if x.prorateByCountyOrder && x.purchaseNotEncumbrance then .previousUnsecuredCurrentSecured
         else .unsecuredFormerNoLien)
  else some .noDirectionUnder531point2a
theorem following_july (x : RealLien) (p : Place) :
    listing x = some p ↔ x.event.valid ∧ x.assessmentAndRollEntry.valid ∧
     (p ≠ .noDirectionUnder531point2a ↔ 20250701 < x.event.stamp ∧
                 x.event.stamp < x.assessmentAndRollEntry.stamp ∧ x.bonaFideForValue) ∧
     (p = .previousUnsecuredCurrentSecured ↔
                   p ≠ .noDirectionUnder531point2a ∧ x.purchaseNotEncumbrance ∧ x.prorateByCountyOrder) := by
  unfold listing EscapeRoll.unsecured
  cases p <;> grind
def purchaseJuly (day : Nat) : Escape :=
  ⟨true,7000,false,false,true,false,some ⟨2025,7,day⟩⟩
def afterJuly (ordered : Bool) : RealLien :=
  ⟨true,true,⟨2025,7,2⟩,⟨2026,6,23⟩,ordered⟩
theorem purchaser_waiver :
    recalculated (purchaseJuly 1) = some ⟨true,7000,0,false⟩ ∧
    recalculated (purchaseJuly 2) = some ⟨true,7000,175000,true⟩ ∧
    listing (afterJuly false) = some .unsecuredFormerNoLien ∧
    listing (afterJuly true) = some .previousUnsecuredCurrentSecured := by decide +kernel
end TaxLaw.RealLaw
