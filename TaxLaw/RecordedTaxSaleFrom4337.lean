import TaxLaw.SingleRuleBinding
import TaxLaw.AbstractRedemption
import TaxLaw.RedemptionCost

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedTaxSaleFrom4337Question where
  | restartingCA4337 («priorDefault» : Bool) («newFirstPaid» : Bool) («totalBackWithInterest» : Nat)
  | abstractFormCA4372 («allUnpaidInformation» : Bool) («controllerForm» : Bool)
  | postEachCA4373 («defaultedUnpaid» : Nat) («year» : Nat) («defaultYear» : Nat)
  | certifyCA4374 («completionOrInsertion» : Bool)
  | correctCA4375 («formDescriptionOrClerical» : Bool) («otherwiseRollEligible» : Bool)
  | evidenceCA4376 («abstractOrCollectorCertifiedCopy» : Bool) («showsUnpaid» : Bool)
  | presumedSatisfiedCA4378 («rolledAway» : Bool) («omitted» : Bool) («previouslyRecorded» : Bool) («protectedRecentDeed» : Bool)
  | afterOmissionCA4379 («destroyedAndOmitted» : Bool) («d» : Date) («issued» : Date) («recorded» : Option Date) («today» : Date)
  deriving Repr, ToJson, FromJson

def recordedTaxSaleFrom4337Plan : RecordedTaxSaleFrom4337Question → Plan Finding
  | .restartingCA4337 a0 a1 a2 =>
    let d : SourceReading.Decision (Nat × Bool) := OwnerRedemption.restarting.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"4337",[[computed d]]⟩
  | .abstractFormCA4372 a0 a1 =>
    let d : SourceReading.Decision Bool := OwnerRedemption.abstractForm.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4372",[[predicate d]]⟩
  | .postEachCA4373 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Nat) := OwnerRedemption.postEach.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"4373",[[optional d]]⟩
  | .certifyCA4374 a0 =>
    let d : SourceReading.Decision (Bool × Bool) := OwnerRedemption.certify.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"4374",[[computed d]]⟩
  | .correctCA4375 a0 a1 =>
    let d : SourceReading.Decision Bool := OwnerRedemption.correct.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4375",[[predicate d]]⟩
  | .evidenceCA4376 a0 a1 =>
    let d : SourceReading.Decision Bool := OwnerRedemption.evidence.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"4376",[[predicate d]]⟩
  | .presumedSatisfiedCA4378 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := OwnerRedemption.presumedSatisfied.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"4378",[[predicate d]]⟩
  | .afterOmissionCA4379 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Option String) := OwnerRedemption.afterOmission.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"4379",[[optional d]]⟩

def recordedTaxSaleFrom4337Rule := readPlan recordedTaxSaleFrom4337Plan
theorem recordedTaxSaleFrom4337_cases (k : String) (x : RecordedTaxSaleFrom4337Question) (v : Judgments Finding) :
    resolve (recordedTaxSaleFrom4337Rule k) x = some v ↔ permits (recordedTaxSaleFrom4337Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
