import TaxLaw.TaxRuling
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open TraderRights
structure Opinion where
  facts : Ruling
  stateTaxpayerIsRequestor : Bool
  stateRequestedLegalRulingAsSuch : Bool
  chiefCounselOrDesigneeSigned : Bool
  deriving Repr, FromJson, ToJson

/-- Amounts in Ruling are the portions attributable to the specific
    reliance. The §6404(f) result is mandatory. The §21012 results
    are ceilings on discretionary relief. -/
def relianceRelief (k : String) (q : Opinion) : Option (Resolution Reductions) := do
  let x := q.facts
  let federal := x.author == .officialIRS
  guard (if federal then k=="US:6404" else k=="21012")
  let proper := q.stateTaxpayerIsRequestor &&
    (x.author  !=  .FTBChiefCounsel || (q.stateRequestedLegalRulingAsSuch && q.chiefCounselOrDesigneeSigned))
  let no := Reductions.mk 0 0 0
  let subject := if federal then relies x && x.federalError else specific x
  let blocked := if federal then x.federalChargeResultsFromInsufficientOrInaccurateFacts else !proper
  return ⟨subject,blocked,no,reductions x,no⟩

def opinion (who : Advisor) : Opinion := ⟨statement who,true,true,true⟩

theorem officers_and_remedies :
  resolve (relianceRelief "US:6404") (opinion .officialIRS)=some ⟨380000,0,0⟩ ∧
  resolve (relianceRelief "21012") (opinion .FTBStaff)=some ⟨0,0,590000⟩ ∧
  resolve (relianceRelief "21012") (opinion .FTBChiefCounsel)=some ⟨0,4200000,590000⟩ ∧
  resolve (relianceRelief "21012") {opinion .FTBChiefCounsel with stateTaxpayerIsRequestor:=false}=
    some ⟨0,0,0⟩ := by decide +kernel

theorem scope_of_advice (k : String) (x : Opinion) (v : TraderRights.Reductions) :
    resolve (relianceRelief k) x=some v ↔ permits (relianceRelief k) x v :=
  prescribed_effect (relianceRelief k) x v
end TaxLaw.ReturnsAndCollectionLaw
