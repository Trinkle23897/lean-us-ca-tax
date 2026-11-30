import TaxLaw.LiabilityWithoutReturn
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive AssessmentDiscretionQuestion where
  | ca30201 (facts : AgencyAssessment)
  | ca38411 (facts : AgencyAssessment)
  | ca40071 (facts : AgencyAssessment)
  | ca41070 (facts : AgencyAssessment)
  | ca60310 (facts : AgencyAssessment)
  | ca7670 (facts : AgencyAssessment)
  | ca8776 (facts : AgencyAssessment)
  | ca6481 (facts : AgencyAssessment)
  | ca32271 (facts : AgencyAssessment)
  | ca43201 (facts : AgencyAssessment)
  | ca43201x01 (facts : AgencyAssessment)
  | ca45201 (facts : AgencyAssessment)
  | ca46201 (facts : AgencyAssessment)
  | ca50113 (facts : AgencyAssessment)
  | ca55061 (facts : AgencyAssessment)
  deriving Repr, ToJson, FromJson

def assessmentDiscretionPlan : AssessmentDiscretionQuestion → Plan Effect
  | .ca30201 x => standaloneDetermination "30201" x
  | .ca38411 x => standaloneDetermination "38411" x
  | .ca40071 x => standaloneDetermination "40071" x
  | .ca41070 x => standaloneDetermination "41070" x
  | .ca60310 x => standaloneDetermination "60310" x
  | .ca7670 x => standaloneDetermination "7670" x
  | .ca8776 x => standaloneDetermination "8776" x
  | .ca6481 x => standaloneDetermination "6481" x
  | .ca32271 x => completeDetermination "32271" x
  | .ca43201 x => completeDetermination "43201" x
  | .ca43201x01 x => completeDetermination "43201.01" x
  | .ca45201 x => completeDetermination "45201" x
  | .ca46201 x => completeDetermination "46201" x
  | .ca50113 x => completeDetermination "50113" x
  | .ca55061 x => completeDetermination "55061" x

abbrev assessmentDiscretionRule := readPlan assessmentDiscretionPlan
theorem assessmentDiscretion_cases (key : String) (x : AssessmentDiscretionQuestion) (v : Judgments Effect) :
    resolve (assessmentDiscretionRule key) x = some v ↔ permits (assessmentDiscretionRule key) x v :=
  prescribed_effect _ _ _

inductive AssessedDeficiencyPenaltiesQuestion where
  | ca30204 (facts : AssessedConduct)
  | ca38414 (facts : AssessedConduct)
  | ca40074 (facts : AssessedConduct)
  | ca41073 (facts : AssessedConduct)
  | ca60312 (facts : AssessedConduct)
  | ca7672 (facts : AssessedConduct)
  | ca8779 (facts : AssessedConduct)
  | ca6484 (facts : AssessedConduct)
  | ca30205 (facts : AssessedConduct)
  | ca38415 (facts : AssessedConduct)
  | ca40075 (facts : AssessedConduct)
  | ca41074 (facts : AssessedConduct)
  | ca60313 (facts : AssessedConduct)
  | ca7673 (facts : AssessedConduct)
  | ca8780 (facts : AssessedConduct)
  | ca6485 (facts : AssessedConduct)
  | ca30224 (facts : AssessedConduct)
  | ca38424 (facts : AssessedConduct)
  | ca40084 (facts : AssessedConduct)
  | ca41083 (facts : AssessedConduct)
  | ca46254 (facts : AssessedConduct)
  | ca8804 (facts : AssessedConduct)
  | ca6514 (facts : AssessedConduct)
  | ca60303 (facts : AssessedConduct)
  | ca7662 (facts : AssessedConduct)
  deriving Repr, ToJson, FromJson

def assessedDeficiencyPenaltiesPlan : AssessedDeficiencyPenaltiesQuestion → Plan Effect
  | .ca30204 x => assessedFaultRows "30204" .neglect x
  | .ca38414 x => assessedFaultRows "38414" .neglect x
  | .ca40074 x => assessedFaultRows "40074" .neglect x
  | .ca41073 x => assessedFaultRows "41073" .neglect x
  | .ca60312 x => assessedFaultRows "60312" .neglect x
  | .ca7672 x => assessedFaultRows "7672" .neglect x
  | .ca8779 x => assessedFaultRows "8779" .neglect x
  | .ca6484 x => assessedFaultRows "6484" .neglect x
  | .ca30205 x => assessedFaultRows "30205" .evasion x
  | .ca38415 x => assessedFaultRows "38415" .evasion x
  | .ca40075 x => assessedFaultRows "40075" .evasion x
  | .ca41074 x => assessedFaultRows "41074" .evasion x
  | .ca60313 x => assessedFaultRows "60313" .evasion x
  | .ca7673 x => assessedFaultRows "7673" .evasion x
  | .ca8780 x => assessedFaultRows "8780" .evasion x
  | .ca6485 x => assessedFaultRows "6485" .evasion x
  | .ca30224 x => assessedFaultRows "30224" .failedReturn x
  | .ca38424 x => assessedFaultRows "38424" .failedReturn x
  | .ca40084 x => assessedFaultRows "40084" .failedReturn x
  | .ca41083 x => assessedFaultRows "41083" .failedReturn x
  | .ca46254 x => assessedFaultRows "46254" .failedReturn x
  | .ca8804 x => assessedFaultRows "8804" .failedReturn x
  | .ca6514 x => assessedFaultRows "6514" .failedReturn x
  | .ca60303 x => assessedFaultRows "60303" .failedReturn x
  | .ca7662 x => assessedFaultRows "7662" .failedReturn x

abbrev assessedDeficiencyPenaltiesRule := readPlan assessedDeficiencyPenaltiesPlan
theorem assessedDeficiencyPenalties_cases (key : String) (x : AssessedDeficiencyPenaltiesQuestion) (v : Judgments Effect) :
    resolve (assessedDeficiencyPenaltiesRule key) x = some v ↔ permits (assessedDeficiencyPenaltiesRule key) x v :=
  prescribed_effect _ _ _

inductive RegisteredOutOfStateQuestion where
  | ca6485x1 (facts : RegistrationEvasion)
  deriving Repr, ToJson, FromJson

def registeredOutOfStatePlan : RegisteredOutOfStateQuestion → Plan Effect
  | .ca6485x1 x => registrationPenaltyRows "6485.1" x

abbrev registeredOutOfStateRule := readPlan registeredOutOfStatePlan
theorem registeredOutOfState_cases (key : String) (x : RegisteredOutOfStateQuestion) (v : Judgments Effect) :
    resolve (registeredOutOfStateRule key) x = some v ↔ permits (registeredOutOfStateRule key) x v :=
  prescribed_effect _ _ _

inductive UnreportedMeasuresQuestion where
  | ca30221 (facts : MissingReturnFacts)
  | ca32291 (facts : MissingReturnFacts)
  | ca38421 (facts : MissingReturnFacts)
  | ca40081 (facts : MissingReturnFacts)
  | ca41080 (facts : MissingReturnFacts)
  | ca46251 (facts : MissingReturnFacts)
  | ca8801 (facts : MissingReturnFacts)
  | ca6511 (facts : MissingReturnFacts)
  | ca60301 (facts : MissingReturnFacts)
  | ca7660 (facts : MissingReturnFacts)
  deriving Repr, ToJson, FromJson

def unreportedMeasuresPlan : UnreportedMeasuresQuestion → Plan Effect
  | .ca30221 x => noReturnDetermination "30221" x
  | .ca32291 x => noReturnDetermination "32291" x
  | .ca38421 x => noReturnDetermination "38421" x
  | .ca40081 x => noReturnDetermination "40081" x
  | .ca41080 x => noReturnDetermination "41080" x
  | .ca46251 x => noReturnDetermination "46251" x
  | .ca8801 x => noReturnDetermination "8801" x
  | .ca6511 x => noReturnDetermination "6511" x
  | .ca60301 x => noReturnDetermination "60301" x
  | .ca7660 x => noReturnDetermination "7660" x

abbrev unreportedMeasuresRule := readPlan unreportedMeasuresPlan
theorem unreportedMeasures_cases (key : String) (x : UnreportedMeasuresQuestion) (v : Judgments Effect) :
    resolve (unreportedMeasuresRule key) x = some v ↔ permits (unreportedMeasuresRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
