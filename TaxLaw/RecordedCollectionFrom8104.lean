import TaxLaw.SingleRuleBinding
import TaxLaw.AgencyProtections
import TaxLaw.ConstructionFuel
import TaxLaw.DieselVendor
import TaxLaw.RefundHearing

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedCollectionFrom8104Question where
  | inspectCA8104 («demand» : Bool) («ignored» : Bool) («refundDate» : Date)
  | extendCA8104_5 («notYetUsed» : Bool) («writtenTimely» : Bool) («volumeDateMethodAndEquipment» : Bool)
  | threeYearsCA8105 («purchase» : Date) («invoiceLater» : Option Date) («submitted» : Date)
  | insteadCA8106 («eligibleClaim» : Bool) («eligibleTaxpayer» : Bool) («authorizedRefundAsCredit» : Bool) («amount» : Nat)
  | lossCA8107 («lostHandlingTransportStorage» : Bool)
  | noInjunctionCA8146 («againstStateOrOfficer» : Bool) («barsCollection» : Bool)
  | assignmentCA8152 («assignee» : Bool) («acquiredBusiness» : Bool) («deemedActualPayer» : Bool)
  | noInjunctionCA9171 («againstStateOrOfficer» : Bool) («barsCollection» : Bool)
  | assignmentCA9175 («assignee» : Bool) («acquiredBusiness» : Bool) («deemedActualPayer» : Bool)
  | cigaretteReportCA30459_8 («quarter» : Nat)
  deriving Repr, ToJson, FromJson

def recordedCollectionFrom8104Plan : RecordedCollectionFrom8104Question → Plan Finding
  | .inspectCA8104 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Option Date) := ExciseReimbursement.inspect_8104.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"8104",[[computed d]]⟩
  | .extendCA8104_5 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.extend_8104_5.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"8104.5",[[predicate d]]⟩
  | .threeYearsCA8105 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.threeYears_8105.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"8105",[[predicate d]]⟩
  | .insteadCA8106 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Nat × Nat) := ExciseReimbursement.instead_8106.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"8106",[[computed d]]⟩
  | .lossCA8107 a0 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.loss_8107.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"8107",[[predicate d]]⟩
  | .noInjunctionCA8146 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.noInjunction_8146.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"8146",[[predicate d]]⟩
  | .assignmentCA8152 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.assignment_8152.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"8152",[[predicate d]]⟩
  | .noInjunctionCA9171 a0 a1 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.noInjunction_9171.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"9171",[[predicate d]]⟩
  | .assignmentCA9175 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := ExciseReimbursement.assignment_9175.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"9175",[[predicate d]]⟩
  | .cigaretteReportCA30459_8 a0 =>
    let d : SourceReading.Decision (Option Nat) := SharedRemedies.cigaretteReport_30459_8.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"30459.8",[[optional d]]⟩

def recordedCollectionFrom8104Rule := readPlan recordedCollectionFrom8104Plan
theorem recordedCollectionFrom8104_cases (k : String) (x : RecordedCollectionFrom8104Question) (v : Judgments Finding) :
    resolve (recordedCollectionFrom8104Rule k) x = some v ↔ permits (recordedCollectionFrom8104Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
