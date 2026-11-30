import TaxLaw.CompanyAndShareholder
import TaxLaw.EstateTrustTax
namespace TaxLaw.EntityIncomeLaw
open Lean
/-- Status under federal Part II is a same-year rule. For the
    linked election look to its *effective year*. -/
inductive TrustEvent where
   | none | elected | terminated | revoked
   deriving Repr,ToJson,FromJson,DecidableEq

structure TrustElection where
   yearBeginning : Nat
   recognizedFederally : Bool
   federalAction : TrustEvent
   federalElectionEffectiveYear : Option Nat
   deriving Repr,ToJson,FromJson

structure LocalTreatment where
   recognizedInState : Bool
   boundElectionActionInParts10_10_2and11 : Option TrustEvent
   federalQualificationPenaltyExcluded : Bool
   deriving Repr,DecidableEq,ToJson

def linked (p : TrustElection) :=
   p.federalElectionEffectiveYear.any (fun y => 2001≤y && y≤p.yearBeginning)

def trustAction (p : TrustElection) : LocalTreatment :=
    ⟨p.recognizedFederally, if linked p then some p.federalAction else none,p.yearBeginning≥2005⟩

theorem election_and_relief (p : TrustElection) (r : LocalTreatment) :
    some (trustAction p) = some r ↔ r.recognizedInState=p.recognizedFederally ∧
    ((linked p ∧ r.boundElectionActionInParts10_10_2and11=some p.federalAction) ∨
    (¬linked p ∧ r.boundElectionActionInParts10_10_2and11=none)) ∧
    (r.federalQualificationPenaltyExcluded ↔ 2005≤p.yearBeginning) := by
    cases r; simp [trustAction]; grind

deriving instance Repr, ToJson, FromJson for Funds.Foreclosed, Funds.Period

inductive Distress where
    | revokedNoSubsequentStateElection | unavailableWithoutFederalElection
    | propertyOutsideGraceOrOtherConditions | federalElectionBinds
    deriving Repr,DecidableEq,ToJson

def seizedAsset (x : Funds.Foreclosed) : Distress :=
   if x.revoked then .revokedNoSubsequentStateElection
   else if !x.electedFederal then .unavailableWithoutFederalElection
   else if Funds.eligibleForeclosure x then .federalElectionBinds else .propertyOutsideGraceOrOtherConditions

theorem foreclosure_choice (x : Funds.Foreclosed) (r : Distress) :
   some (seizedAsset x)=some r ↔
    (x.revoked ∧ r = .revokedNoSubsequentStateElection) ∨
    (¬x.revoked ∧ ((¬x.electedFederal ∧ r = .unavailableWithoutFederalElection) ∨
       (x.electedFederal ∧ ((x.propertyAcquisitionAndGraceConditions ∧ r = .federalElectionBinds) ∨
        (¬x.propertyAcquisitionAndGraceConditions ∧ r = .propertyOutsideGraceOrOtherConditions))))) := by
    simp [seizedAsset,Funds.eligibleForeclosure]; grind

/-- One property, one non-excluded service or operation. The
    amount is expressed in half-dollar units to preserve the
    exact 150% deemed-cost and 1% limits. -/
structure TenantService where
   independentContractorWithNoIncomeToTrustOrTaxableSubsidiary : Bool
   wouldBeExcludedUnder512b3In511a2 : Bool
   wouldBeExcludedUnder512b3In17651bOr23731 : Bool
   serviceIncome : Nat
   directCost : Nat
   allPropertyAmountsForPercentage : Nat
   deriving Repr,ToJson,FromJson

def exemptService (ca : Bool) (x : TenantService) :=
   x.independentContractorWithNoIncomeToTrustOrTaxableSubsidiary ||
    (if ca then x.wouldBeExcludedUnder512b3In17651bOr23731 else x.wouldBeExcludedUnder512b3In511a2)
def serviceFloor (x : TenantService) := max (2*x.serviceIncome) (3*x.directCost)
def disallowedRents (ca : Bool) (x : TenantService) : Option Nat :=
   let all := 2*x.allPropertyAmountsForPercentage
   let n := serviceFloor x
   if exemptService ca x then some 0
   else if n>all then none
   else some (if n*100>all then all else n)

theorem impermissible_services (ca : Bool) (x : TenantService) (n : Nat) :
   disallowedRents ca x=some n ↔
   let part := serviceFloor x
   let all := 2*x.allPropertyAmountsForPercentage
   (exemptService ca x ∧ n=0) ∨
   (¬exemptService ca x ∧ part≤all ∧ ((100*part≤all ∧ n=part) ∨ (all<100*part ∧ n=all))) := by
    simp [disallowedRents]; grind

theorem calendar_restricted (p : Funds.Period) (v : Bool × Bool) :
    some (Funds.calendar p)=some v ↔
     (v.1 ↔ p.usesCalendarYear ∨ (p.reitOnOrBefore19761004 ∧ ¬p.changingPeriod)) ∧
     (v.2 ↔ p.usesCalendarYear ∧ p.changingPeriod ∧ p.noActiveBusinessChangeForElection) := by
    cases v; simp [Funds.calendar]; grind

def trustQuarter (p : Nat × Funds.Investments) :=
    if (p.1==2025 || p.1==2026) && Funds.quarterValid p.2 then
       some (Funds.generalQuarter p.1 p.2 && Funds.specificQuarter p.2) else none

theorem effective_subsidiary_limit (p : Nat × Funds.Investments) (b : Bool) :
    trustQuarter p=some b ↔
     let q := p.2
     (p.1=2025 ∨ p.1=2026) ∧ Funds.quarterValid q ∧
     (b ↔ 3*q.total≤4*q.propertyCashAndGovernment ∧ 4*q.otherSecurities≤q.total ∧
      (if p.1=2025 then 5*q.subsidiaries else 4*q.subsidiaries)≤q.total ∧
      4*q.nonqualifiedPublicDebt≤q.total ∧ 20*q.maxIssuer≤q.total ∧ q.maxVoteBP≤1000 ∧ q.maxIssueValueBP≤1000) := by
    rcases p with ⟨y,q⟩
    by_cases a : y=2025 <;> by_cases c : y=2026 <;>
     simp [trustQuarter,Funds.generalQuarter,Funds.limitTRS,Funds.specificQuarter,a,c] <;> grind
end TaxLaw.EntityIncomeLaw
