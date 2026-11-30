import TaxLaw.CaliforniaTaxOrder
import TaxLaw.CaliforniaDeferredClaims

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CapOrElection where
  | tax23036 (x : TaxAndTurns)
  | tax23036z2 (x : StateCreditUnit)
  | tax17039z3 (x : StateCreditUnit)
  | tax23036z3 (x : StateCreditUnit)
  | tax17039z4 (x : StateCreditUnit)
  | tax23036z4 (x : StateCreditUnit)
  | tax17039z5 (x : ElectedCreditFacts)
  | tax23036z5 (x : ElectedCreditFacts)
  | tax17039z6 (x : StateCreditUnit)
  | tax23036z6 (x : StateCreditUnit)
  deriving Repr, FromJson, ToJson

def businessCreditTurnsPlan : CapOrElection → Plan Effect
  | .tax23036 x => ⟨"23036",franchiseOrderRows x⟩
  | .tax23036z2 x => ⟨"23036.2",vintageHalfRows x⟩
  | .tax17039z3 x => ⟨"17039.3",capRecoveryRows false x⟩
  | .tax23036z3 x => ⟨"23036.3",capRecoveryRows true x⟩
  | .tax17039z4 x => ⟨"17039.4",fixedCeilingRows false x⟩
  | .tax23036z4 x => ⟨"23036.4",fixedCeilingRows true x⟩
  | .tax17039z5 x => ⟨"17039.5",capitalElectionRows false x⟩
  | .tax23036z5 x => ⟨"23036.5",capitalElectionRows true x⟩
  | .tax17039z6 x => ⟨"17039.6",percentageRows false x⟩
  | .tax23036z6 x => ⟨"23036.6",percentageRows true x⟩

abbrev businessCreditTurnsRule := readPlan businessCreditTurnsPlan
theorem businessCreditTurns_cases (k : String) (q : CapOrElection) (v : Judgments Effect) :
    resolve (businessCreditTurnsRule k) q = some v ↔ permits (businessCreditTurnsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
