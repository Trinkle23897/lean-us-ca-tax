import TaxLaw.FilingDuty

namespace TaxLaw.Returns
open SourceReading

-- Separate §18505 fiduciary thresholds. Do not substitute §18501's
-- indexed filing thresholds or infer that the 541 AMT tests disappear.
inductive Principal where
  | individual (married : Bool) (gross : Nat) (agi : Int)
  | estate (gross : Nat) (net : Int)
  | trust (gross : Nat) (net : Int) (treatedAsCorporation : Bool)
  | deathYearOrEarlier (requiredButUnfiled : Bool)

def needs : Principal → Bool
  | .individual m g n => n > (if m then 16000 else 8000) || g > (if m then 20000 else 10000)
  | .estate g n => g > 10000 || n > 1000
  | .trust g n treated => !treated && (g > 10000 || n > 100)
  | .deathYearOrEarlier missing => missing

structure Agent where
  taxablePart10 : Bool
  partialIndividualReceiver : Bool
  actsFor : Principal

def requiredAgent (x : Agent) :=
  x.taxablePart10 && !x.partialIndividualReceiver && needs x.actsFor

def fiduciary : Article "CA:18505" := ⟨direct requiredAgent
  (fun _ => "Itemize gross income, deductions and credits under written declaration subject to perjury")⟩

theorem trust_boundary (g n : Nat) :
    needs (.trust g n false) = true ↔ 10000 < g ∨ 100 < n := by simp [needs]; omega

structure Substitute where
  due18501 : Bool
  deceased : Bool
  unable : Bool
  partialReceiver : Bool

def deceased : Article "CA:18505.3" := ⟨direct (fun x : Substitute => x.due18501 && x.deceased)
  (fun _ => Filer.decedentRepresentative)⟩
def unable : Article "CA:18505.6" := ⟨direct
  (fun x : Substitute => x.due18501 && x.unable && !x.deceased && !x.partialReceiver)
  (fun _ => Filer.agentGuardianOrCustodian)⟩

structure ExemptTrust where
  exempt : Bool
  qualified401a : Bool
  changedOrganizationPurposeOrOperations : Bool
  unrelatedBusinessTaxable : Int

inductive TrustReport where
  | excused | regularRules | officerUnderPerjuryFourthMonth15
  deriving DecidableEq

def trustDuty (x : ExemptTrust) :=
  if x.unrelatedBusinessTaxable > 1000 then TrustReport.officerUnderPerjuryFourthMonth15
  else if !x.qualified401a || x.changedOrganizationPurposeOrOperations ||
          x.unrelatedBusinessTaxable > 0 then .regularRules else .excused

def exemptTrust : Article "CA:18506" := ⟨direct ExemptTrust.exempt trustDuty⟩

theorem unrelated_filing (x : ExemptTrust) :
    trustDuty x = .officerUnderPerjuryFourthMonth15 ↔ x.unrelatedBusinessTaxable > 1000 := by
  unfold trustDuty; split <;> simp_all; split <;> simp_all

structure CoAgents where
  estateTrustOrBankruptcy7or11 : Bool
  count : Nat
  regulationsMet : Bool
  declaresKnowledgeTruthAndCorrectness : Bool

def coAgents : Article "CA:18508" := ⟨direct (fun x : CoAgents => x.estateTrustOrBankruptcy7or11 || x.count ≥ 2)
  (fun x => (x.estateTrustOrBankruptcy7or11,x.count ≥ 2 && x.regulationsMet && x.declaresKnowledgeTruthAndCorrectness))⟩
def bindsAgent : Article "CA:18509" := ⟨direct requiredAgent (fun _ => ["Part 10","Part 10.2"])⟩

end TaxLaw.Returns
