import TaxLaw.CertifiedScreenAmount
namespace TaxLaw.StateCreditLaw
open Lean
/-- Inputs about project labor agreements require Public Contract
    Code 2500(b)(1), coverage of all tiers, the relevant obligation
    and an arbitration remedy. Public-work rules remain external. -/
structure FilmConstruction where
   whollyPublicWork : Bool
   certifiedPublicOrPrevailing : Bool
   prevailingTermInContracts : Bool
   allNonpublicWorkersPaidApplicableRate : Bool
   certifiedSkilledWorkforce : Bool
   allContractsRequireSkilledAndAllTiersUseIt : Bool
   allCoveredWageArbitration : Bool
   allCoveredSkillArbitration : Bool
   assessmentIssued : Bool
   projectOngoing : Bool
   approvedApprentice : Bool
   ordinaryRate : Nat
   apprenticeRate : Nat
   deriving Repr,ToJson,FromJson

structure WageEnforcement where
   openVerified1776Records : Bool
   commissioner1741Review1742Months : Nat
   workerAndJointCommitteeRemedies : Bool
   contractorSubAndSurety1742_1 : Bool
   deriving Repr,ToJson,DecidableEq

structure WorkEffects where
   satisfiesWorkAndCertificationTests : Bool
   prevailingFloorOnNonpublicPart : Option Nat
   specialEnforcement : Option WageEnforcement
   contractorSkillDutyAtEveryTier : Bool
   taxpayerTreatedAsAwardingBody : Bool
   skillViolationSubjectTo2603 : Bool
   monthlyPublicCFCReports : Bool
   deriving Repr,ToJson,DecidableEq

def constructionTests (x : FilmConstruction) :=
  x.certifiedPublicOrPrevailing && x.certifiedSkilledWorkforce &&
  x.allContractsRequireSkilledAndAllTiersUseIt &&
    (x.whollyPublicWork || (x.prevailingTermInContracts && x.allNonpublicWorkersPaidApplicableRate))

def studioLabor (x : FilmConstruction) : WorkEffects :=
  let rate := if x.whollyPublicWork then none
      else some (if x.approvedApprentice then x.apprenticeRate else x.ordinaryRate)
  let enforce := if x.whollyPublicWork || x.allCoveredWageArbitration then none
      else some (WageEnforcement.mk true 18 true x.assessmentIssued)
  let conditions := x.certifiedSkilledWorkforce && !x.allCoveredSkillArbitration
  ⟨constructionTests x,rate,enforce,x.certifiedSkilledWorkforce,conditions,conditions,
    conditions && x.projectOngoing⟩

def privatelyEnforceable (x : FilmConstruction) := ¬x.whollyPublicWork ∧ ¬x.allCoveredWageArbitration
  deriving Decidable

theorem separate_arbitration_carveouts (x : FilmConstruction) (v : WorkEffects) :
    some (studioLabor x)=some v ↔
      v.satisfiesWorkAndCertificationTests=constructionTests x ∧
      v.prevailingFloorOnNonpublicPart=(if x.whollyPublicWork then none
           else some (if x.approvedApprentice then x.apprenticeRate else x.ordinaryRate)) ∧
      v.specialEnforcement=(if privatelyEnforceable x then some ⟨true,18,true,x.assessmentIssued⟩ else none) ∧
      v.contractorSkillDutyAtEveryTier=x.certifiedSkilledWorkforce ∧
      (v.taxpayerTreatedAsAwardingBody ↔ x.certifiedSkilledWorkforce ∧ ¬x.allCoveredSkillArbitration) ∧
      v.skillViolationSubjectTo2603=v.taxpayerTreatedAsAwardingBody ∧
      (v.monthlyPublicCFCReports ↔ x.projectOngoing ∧ v.taxpayerTreatedAsAwardingBody) := by
   cases v
   simp [studioLabor,privatelyEnforceable];grind

theorem arbitration_does_not_remove_pay_or_skill_duty (x : FilmConstruction) (w s : Bool) :
    let q := studioLabor {x with allCoveredWageArbitration:=w,allCoveredSkillArbitration:=s}
    q.prevailingFloorOnNonpublicPart=(studioLabor x).prevailingFloorOnNonpublicPart ∧
    q.contractorSkillDutyAtEveryTier=(studioLabor x).contractorSkillDutyAtEveryTier ∧
    q.satisfiesWorkAndCertificationTests=(studioLabor x).satisfiesWorkAndCertificationTests := by
    exact ⟨rfl,rfl,rfl⟩

def buildingWork (arbitrateWages arbitrateSkills : Bool) : FilmConstruction :=
  ⟨false,true,true,true,true,true,arbitrateWages,arbitrateSkills,!arbitrateWages,true,true,4500,2600⟩
end TaxLaw.StateCreditLaw
