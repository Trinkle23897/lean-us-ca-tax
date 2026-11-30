import TaxLaw.CaliforniaIncomeThresholds
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Returns (Agent Substitute CoAgents ExemptTrust)
open California (Date)

inductive StateFiler where
 | stateIncomeReport (household : HouseholdThreshold)
 | reportForPrincipal (fiduciary : Agent)
 | reportDecedent (person : Substitute)
 | reportIncapacity (person : Substitute)
 | exemptTrustReturn (trust : ExemptTrust) (close : Date) (holidays : List Date)
 | severalFiduciaries (fiduciaries : CoAgents)
 | responsibilitiesOfFiduciary (fiduciary : Agent)
 deriving Repr, ToJson, FromJson

def fiduciarySuffices (q : CoAgents) :=
   q.count≥2 && q.regulationsMet && q.declaresKnowledgeTruthAndCorrectness

def stateFilingPlan : StateFiler → Plan FilingEffect
 | .stateIncomeReport q => householdReturns q
 | .reportForPrincipal q => ⟨"18505",fiduciaryRows q⟩
 | .reportDecedent q => sentence "18505.3" (clause (q.due18501 ∧ q.deceased) False
       (.filingAgent .decedentRepresentative))
 | .reportIncapacity q => sentence "18505.6" (clause (q.due18501 ∧ q.unable)
       (q.deceased ∨ q.partialReceiver) (.filingAgent .agentGuardianOrCustodian))
 | .exemptTrustReturn q close holidays =>
   let r := Returns.trustDuty q
   let officer := q.exempt && r == .officerUnderPerjuryFourthMonth15
   ⟨"18506",[[
      clause (q.exempt ∧ q.qualified401a) (r ≠ .excused) (.dutyToFile false),
      fileNotice (q.exempt && r == .regularRules) false "Exemption from return requirement unavailable. Test ordinary duty.",
      fileNotice officer false "Executive officer verifies the FTB-prescribed return under penalty of perjury.",
      clause (officer ∧ close.valid) False (.lastDate (Returns.following (Returns.fifteenth close 4) holidays))]]⟩
 | .severalFiduciaries q => ⟨"18508",[
      [clause q.estateTrustOrBankruptcy7or11 False (.filingAgent .fiduciary)],
      [fileNotice (q.count≥2) (!fiduciarySuffices q)
        "One joint fiduciary suffices under FTB regulations, declaring sufficient knowledge and truth to best knowledge and belief."]]⟩
 | .responsibilitiesOfFiduciary q => sentence "18509"
    (fileNotice (Returns.requiredAgent q) false "Fiduciary is subject to individual rules of Parts 10 and 10.2.")

theorem incapacity_bar (p : Substitute) (h : p.partialReceiver) :
   claimAt (decidePlan (stateFilingPlan (.reportIncapacity p))) 0 0 ≠
      some (.enacted (.filingAgent .agentGuardianOrCustodian)) := by
  simp [claimAt,decidePlan,stateFilingPlan,sentence,judge,clause,h]; split <;> simp

def trustAgent : Agent := ⟨true,false,.trust 10000 101 false⟩
def businessTrust (income : Int) : StateFiler :=
  .exemptTrustReturn ⟨true,true,false,income⟩ ⟨2025,12,31⟩ []

theorem exempt_trust_days :
   claimAt (decidePlan (stateFilingPlan (businessTrust 1000))) 0 3=some .unmet ∧
   claimAt (decidePlan (stateFilingPlan (businessTrust 1001))) 0 3=
      some (.enacted (.lastDate (some ⟨2026,4,15⟩))) := by decide +kernel

abbrev StateFilerOutcome := Judgments FilingEffect
abbrev taxpayerDutyRule := readPlan stateFilingPlan

theorem taxpayerDuty_cases (k : String) (x : StateFiler) (v : StateFilerOutcome) :
    resolve (taxpayerDutyRule k) x=some v ↔ permits (taxpayerDutyRule k) x v :=
  prescribed_effect (taxpayerDutyRule k) x v
end TaxLaw.CodeConstructionLaw
