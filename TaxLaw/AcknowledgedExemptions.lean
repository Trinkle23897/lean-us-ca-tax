import TaxLaw.DedicationOfAssets
namespace TaxLaw.EntityIncomeLaw
open Lean
open TaxExempt (Claim Recognition recognize byLetter acknowledgment retentionPermitted blocked)

/-- The controlling legal event and the initial form of recognition
    have been identified. Dates here are externally validated YYYYMMDD
    stamps. The 2026 text is available separately for comparison. -/
structure Application where
    facts : Claim
    eventStamp : Nat
    federalExemptionOrSubordinateStamp : Nat
    formedUnderCALaw : Bool
    formationStamp : Nat
    exemptUnderPriorLawWithoutFeeOrFormalApplication : Bool
    statePreviouslySuspendedOrRevokedUnderB3Or4 : Bool
    nowCompliesWithSection : Bool
    deriving Repr, Lean.ToJson, Lean.FromJson

def procedureYear (amended : Bool) (day : Nat) : Bool :=
   if amended then day≥20260930 else 20210101≤day && day<20260930

def procedureReady (amended : Bool) (x : Application) :=
   procedureYear amended x.eventStamp && x.facts.allOtherExemptionTestsPassed &&
     (!x.facts.ftbExercisesDiscretion || retentionPermitted amended x.facts) &&
     !(x.facts.complete3500AndPositiveDetermination && byLetter x.facts)

structure ElectionResult where
    recognition : Recognition
    effectiveNoLaterThan : Option Nat
    stateStatusAfterReinstatementTest : Option Bool
    retroactiveDeterminationPermitted : Bool
    specialPriorDomesticDeterminationPermitted : Bool
    ftbRulesPermitted : Bool
    deriving Repr, Lean.ToJson, DecidableEq

def procedureResult (amended : Bool) (x : Application) : ElectionResult :=
   let r := recognize amended x.facts
   ⟨r, if r.requiredInitialAcknowledgment then some x.federalExemptionOrSubordinateStamp else none,
    if x.statePreviouslySuspendedOrRevokedUnderB3Or4 && !x.nowCompliesWithSection
       then some false else r.stateStatusAtEnd,
    true,x.formedUnderCALaw && x.formationStamp<19700101 &&
       x.exemptUnderPriorLawWithoutFeeOrFormalApplication,true⟩

def readApplication (amended : Bool) (x : Application) :=
   if procedureReady amended x then some (procedureResult amended x) else none

theorem federal_letter (x : Claim) :
   acknowledgment x ↔ x.formedAndRunForNonprofit ∧
      categoryFact true x.organization ∧ TaxExempt.code x.organization∈[3,4,5,6,7,19] ∧
      (x.deliveredToFTB = .individual ∨ x.deliveredToFTB = .coveredGroup true) ∧
      (x.caOrQualifiedCorporation → x.listedSuspendedOrForfeitedAtReceipt → x.bothListsRestored) := by
   simp [acknowledgment,byLetter,blocked,by_category];grind

theorem ftb_determination (x : Claim) :
    TaxExempt.independent x ↔
       (x.formedAndRunForNonprofit ∨ TaxExempt.code x.organization=2 ∨ TaxExempt.code x.organization=25) ∧
       categoryFact true x.organization ∧ x.complete3500AndPositiveDetermination := by
    simp [TaxExempt.independent,by_category,and_assoc]

theorem amended_retention_iff (b : Bool) (x : Claim) :
   retentionPermitted b x ↔ b ∧ acknowledgment x ∧ TaxExempt.code x.organization=3 ∧
      x.noticeDelivered ∧ x.subsequentFederalLoss ≠ .noLoss ∧ x.subsequentFederalLoss ≠ .fraud ∧
      x.subsequentFederalLoss ≠ .diverted ∧ x.subsequentFederalLoss ≠ .delinquent ∧
      x.subsequentFederalLoss ≠ .governance := by
   cases h : x.subsequentFederalLoss <;> simp [retentionPermitted,h] <;> grind

theorem application_route (b : Bool) (x : Application) (v : ElectionResult) :
    readApplication b x=some v ↔
      (if b then 20260930≤x.eventStamp else 20210101≤x.eventStamp ∧ x.eventStamp<20260930) ∧
      x.facts.allOtherExemptionTestsPassed ∧
      (x.facts.ftbExercisesDiscretion → retentionPermitted b x.facts) ∧
      ¬(x.facts.complete3500AndPositiveDetermination ∧ byLetter x.facts) ∧
      v.recognition=recognize b x.facts ∧
      v.effectiveNoLaterThan=(if acknowledgment x.facts then some x.federalExemptionOrSubordinateStamp else none) ∧
      v.stateStatusAfterReinstatementTest=(if x.statePreviouslySuspendedOrRevokedUnderB3Or4 ∧
          ¬x.nowCompliesWithSection then some false else v.recognition.stateStatusAtEnd) ∧
      v.retroactiveDeterminationPermitted ∧ v.ftbRulesPermitted ∧
      (v.specialPriorDomesticDeterminationPermitted ↔ x.formedUnderCALaw ∧
          x.formationStamp<19700101 ∧ x.exemptUnderPriorLawWithoutFeeOrFormalApplication) := by
     have first : (recognize b x.facts).requiredInitialAcknowledgment=acknowledgment x.facts := rfl
     cases v; simp [readApplication,procedureReady,procedureResult,first,procedureYear];grind

def notifyLoss (b : Bool) (loss : TaxExempt.Loss) (discretion : Bool) : Application :=
   ⟨{TaxExempt.letter .individual false loss with ftbExercisesDiscretion := discretion},
       if b then 20260930 else 20250930,19980703,true,19980520,false,false,true⟩
end TaxLaw.EntityIncomeLaw
