import TaxLaw.SingleRuleBinding
import TaxLaw.BondAmortization
import TaxLaw.CorporateDividends
import TaxLaw.DispositionBasis
import TaxLaw.IndividualIRA
import TaxLaw.InterestRules
import TaxLaw.OtherExchanges
import TaxLaw.Patronage

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedIncomeFrom24905_5Question where
  | caDealerMarkCA24905_5 («s» : Nat)
  | company844CA24950_5 («isPL109280s844» : Bool)
  | noPublicLaw126CA24990_1 («amendment114113s126aTo1202» : Bool)
  | olderRevisionCA24344_7 («taxYearBegins» : Nat)
  | educationCoordinationCA17201_7 («pre» : Nat) («excluded529Earnings» : Nat)
  | debtObligationCA24363 («debt» : Bool) («inventory» : Bool) («customers» : Bool)
  | surplusCA24406_6 («before» : Int) («capitalDividend» : Nat) («bylawsAdditional» : Nat)
  deriving Repr, ToJson, FromJson

def recordedIncomeFrom24905_5Plan : RecordedIncomeFrom24905_5Question → Plan Finding
  | .caDealerMarkCA24905_5 a0 =>
    let d : SourceReading.Decision String := Disposition.caDealerMark.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"24905.5",[[computed d]]⟩
  | .company844CA24950_5 a0 =>
    let d : SourceReading.Decision Bool := Disposition.company844.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"24950.5",[[computed d]]⟩
  | .noPublicLaw126CA24990_1 a0 =>
    let d : SourceReading.Decision Bool := Disposition.noPublicLaw126.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"24990.1",[[computed d]]⟩
  | .olderRevisionCA24344_7 a0 =>
    let d : SourceReading.Decision String := Interest.olderRevision.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"24344.7",[[computed d]]⟩
  | .educationCoordinationCA17201_7 a0 a1 =>
    let d : SourceReading.Decision Nat := Adjustment.educationCoordination.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"17201.7",[[computed d]]⟩
  | .debtObligationCA24363 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := DebtCost.debtObligation.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"24363",[[computed d]]⟩
  | .surplusCA24406_6 a0 a1 a2 =>
    let d : SourceReading.Decision Int := Patron.surplus.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"24406.6",[[computed d]]⟩

def recordedIncomeFrom24905_5Rule := readPlan recordedIncomeFrom24905_5Plan
theorem recordedIncomeFrom24905_5_cases (k : String) (x : RecordedIncomeFrom24905_5Question) (v : Judgments Finding) :
    resolve (recordedIncomeFrom24905_5Rule k) x = some v ↔ permits (recordedIncomeFrom24905_5Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
