import TaxLaw.SingleRuleBinding
import TaxLaw.DomicileElection
import TaxLaw.EstateAdministration
import TaxLaw.EstateExpense
import TaxLaw.LegacyCourt
import TaxLaw.LegacyDebt
import TaxLaw.LegacyFiling
import TaxLaw.LegacyLien
import TaxLaw.StateCompromise
import TaxLaw.TitleReport

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedEstateQuestion where
  | personalDebtCA13530 («unpaid» : Nat) («assetsUnderControl» : Nat)
  | remittanceCA13533 («amount» : Nat)
  | collectAsTaxCA13552 («tax» : Nat) («interest» : Nat) («penalty» : Nat)
  | copyBondCA13556 («under13555» : Bool)
  | interstateSuitCA13683 («stateGoingOut» : Bool) («otherReciprocal» : Bool) («certified» : Bool)
  | uniformConstructionCA13810_2 («adopting» : Bool)
  | uniformCompromiseCA13810_3 («articleUsed» : Bool)
  | uniformDomicileCA13820_11 («adopting» : Bool)
  | titleInterstateCA13820_12 («articleUsed» : Bool)
  | federalEvidenceCA13830_7 («practicable» : Bool)
  | controllerCA14101 («withinPart» : Bool)
  | employingCA14102 («necessary» : Bool)
  | ruleMakingCA14103 («administrativeOrEnforcement» : Bool)
  | requestedLawCA14104 («a» : Bool)
  | hearingsCA14201 («toDetermineTax» : Bool)
  | titleLawCA16700 («inThisPart» : Bool)
  | beneficiaryCA16753 («amount» : Nat)
  | officeCA16900 («withinPart» : Bool)
  | gstEmployeesCA16901 («necessary» : Bool)
  | gstRegulationCA16902 («administrativeOrEnforcement» : Bool)
  | selfAppearCA16905 («gstCourtMatter» : Bool)
  | clearedCA16950 («clear» : Bool) («amount» : Nat)
  | successorCA482_1 («missed480b» : Bool)
  | inquiryCA484 («b» : Bool)
  | insurerEvidenceCA487 («b» : Bool)
  | giftCeilingUS2524 («inTotal» : Nat) («aggregateDeductions» : Nat)
  deriving Repr, ToJson, FromJson

def recordedEstatePlan : RecordedEstateQuestion → Plan Finding
  | .personalDebtCA13530 a0 a1 =>
    let d : SourceReading.Decision (Nat × String) := Legacy.personalDebt.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"13530",[[computed d]]⟩
  | .remittanceCA13533 a0 =>
    let d : SourceReading.Decision (String × String × Nat) := Legacy.remittance.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"13533",[[computed d]]⟩
  | .collectAsTaxCA13552 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := Legacy.collectAsTax.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"13552",[[computed d]]⟩
  | .copyBondCA13556 a0 =>
    let d : SourceReading.Decision (String × String) := Legacy.copyBond.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"13556",[[computed d]]⟩
  | .interstateSuitCA13683 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Bool) := Legacy.interstateSuit.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"13683",[[computed d]]⟩
  | .uniformConstructionCA13810_2 a0 =>
    let d : SourceReading.Decision String := Legacy.uniformConstruction.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"13810.2",[[computed d]]⟩
  | .uniformCompromiseCA13810_3 a0 =>
    let d : SourceReading.Decision String := Legacy.uniformCompromise.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"13810.3",[[computed d]]⟩
  | .uniformDomicileCA13820_11 a0 =>
    let d : SourceReading.Decision String := Legacy.uniformDomicile.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"13820.11",[[computed d]]⟩
  | .titleInterstateCA13820_12 a0 =>
    let d : SourceReading.Decision String := Legacy.titleInterstate.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"13820.12",[[computed d]]⟩
  | .federalEvidenceCA13830_7 a0 =>
    let d : SourceReading.Decision String := Legacy.federalEvidence.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"13830.7",[[computed d]]⟩
  | .controllerCA14101 a0 =>
    let d : SourceReading.Decision String := Legacy.controller.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"14101",[[computed d]]⟩
  | .employingCA14102 a0 =>
    let d : SourceReading.Decision String := Legacy.employing.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"14102",[[computed d]]⟩
  | .ruleMakingCA14103 a0 =>
    let d : SourceReading.Decision String := Legacy.ruleMaking.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"14103",[[computed d]]⟩
  | .requestedLawCA14104 a0 =>
    let d : SourceReading.Decision (String × Nat) := Legacy.requestedLaw.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"14104",[[computed d]]⟩
  | .hearingsCA14201 a0 =>
    let d : SourceReading.Decision String := Legacy.hearings.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"14201",[[computed d]]⟩
  | .titleLawCA16700 a0 =>
    let d : SourceReading.Decision String := Legacy.titleLaw.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"16700",[[computed d]]⟩
  | .beneficiaryCA16753 a0 =>
    let d : SourceReading.Decision (String × String × Nat) := Legacy.beneficiary.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"16753",[[computed d]]⟩
  | .officeCA16900 a0 =>
    let d : SourceReading.Decision String := Legacy.office.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"16900",[[computed d]]⟩
  | .gstEmployeesCA16901 a0 =>
    let d : SourceReading.Decision String := Legacy.gstEmployees.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"16901",[[computed d]]⟩
  | .gstRegulationCA16902 a0 =>
    let d : SourceReading.Decision String := Legacy.gstRegulation.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"16902",[[computed d]]⟩
  | .selfAppearCA16905 a0 =>
    let d : SourceReading.Decision String := Legacy.selfAppear.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"16905",[[computed d]]⟩
  | .clearedCA16950 a0 a1 =>
    let d : SourceReading.Decision (String × String × Nat) := Legacy.cleared.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"16950",[[computed d]]⟩
  | .successorCA482_1 a0 =>
    let d : SourceReading.Decision String := Title.successor.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"482.1",[[computed d]]⟩
  | .inquiryCA484 a0 =>
    let d : SourceReading.Decision String := Title.inquiry.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"484",[[computed d]]⟩
  | .insurerEvidenceCA487 a0 =>
    let d : SourceReading.Decision String := Title.insurerEvidence.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"487",[[computed d]]⟩
  | .giftCeilingUS2524 a0 a1 =>
    let d : SourceReading.Decision Nat := Succession.giftCeiling.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"US:2524",[[computed d]]⟩

def recordedEstateRule := readPlan recordedEstatePlan
theorem recordedEstate_cases (k : String) (x : RecordedEstateQuestion) (v : Judgments Finding) :
    resolve (recordedEstateRule k) x = some v ↔ permits (recordedEstateRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
