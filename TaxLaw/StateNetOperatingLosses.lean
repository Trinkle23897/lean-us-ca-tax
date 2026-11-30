import TaxLaw.CaliforniaLossOrigins
import TaxLaw.CaliforniaLegacyLossPrograms
import TaxLaw.CaliforniaLossFreezes

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive NOLAcrossYears where
  | tax17276 (x : AnnualStateLoss)
  | tax24416 (x : AnnualStateLoss)
  | tax25108 (x : TaxLaw.CarryLaw.Member)
  | tax17276z1 (x : TaxLaw.CarryLaw.SpecialProgram)
  | tax24416z1 (x : TaxLaw.CarryLaw.SpecialProgram)
  | tax17276z4 (x : ProgramLoss)
  | tax24416z4 (x : ProgramLoss)
  | tax17276z7 (x : ProgramLoss)
  | tax24416z7 (x : ProgramLoss)
  | tax17276z3 (x : TaxLaw.CarryLaw.PauseYear)
  | tax24416z3 (x : TaxLaw.CarryLaw.PauseYear)
  | tax24416z21 (x : TaxLaw.CarryLaw.PauseYear)
  | tax24416z23 (x : TaxLaw.CarryLaw.PauseYear)
  | tax24416z24 (x : TaxLaw.CarryLaw.PauseYear)
  deriving Repr, FromJson, ToJson

def enterpriseLossCarryPlan : NOLAcrossYears → Plan Effect
  | .tax17276 x => ⟨"17276",annualNOLRows false x⟩
  | .tax24416 x => ⟨"24416",annualNOLRows true x⟩
  | .tax25108 x => ⟨"25108",memberPositionRows x⟩
  | .tax17276z1 x => ⟨"17276.1",electedNOLRows false x⟩
  | .tax24416z1 x => ⟨"24416.1",electedNOLRows true x⟩
  | .tax17276z4 x => ⟨"17276.4",areaLossRows false false x⟩
  | .tax24416z4 x => ⟨"24416.4",areaLossRows true false x⟩
  | .tax17276z7 x => ⟨"17276.7",areaLossRows false true x⟩
  | .tax24416z7 x => ⟨"24416.7",areaLossRows true true x⟩
  | .tax17276z3 x => ⟨"17276.3",suspensionClauses .first false x⟩
  | .tax24416z3 x => ⟨"24416.3",suspensionClauses .first true x⟩
  | .tax24416z21 x => ⟨"24416.21",suspensionClauses .recession true x⟩
  | .tax24416z23 x => ⟨"24416.23",suspensionClauses .pandemic true x⟩
  | .tax24416z24 x => ⟨"24416.24",suspensionClauses .recent true x⟩

abbrev enterpriseLossCarryRule := readPlan enterpriseLossCarryPlan
theorem enterpriseLossCarry_cases (k : String) (q : NOLAcrossYears) (v : Judgments Effect) :
    resolve (enterpriseLossCarryRule k) q = some v ↔ permits (enterpriseLossCarryRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
