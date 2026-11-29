import TaxLaw.CurrencyHedges
namespace TaxLaw.ReplacementLaw
open Lean
/-- This asks which instructions in §1092 govern a mixed account.
    The regulations and §1256(b) classifications are separate inputs. -/
inductive AccountKind where | all1256 | some1256 | no1256
 deriving ToJson,FromJson,DecidableEq,Repr
structure RiskClasses where
  contracts : AccountKind
  ordinaryAndCapital : Bool
  designatedMixedByRegulation : Bool
  hedging1256e : Bool
  identified1092a2 : Bool
  liabilitySubjectToSimilarRules : Bool
  secretaryPrescribesOtherwise : Bool
 deriving Repr,ToJson,FromJson
structure Directions where
 allLegsUnderSection : Bool
 useRegulationsEvenOutside1256d4 : Bool
 specialTimingCharacter : Bool
 liabilityAllocation : Bool
 prescribedGuidance : List String
 deriving Repr,ToJson,DecidableEq
def mandatory := ["1092(a)(2)(D)","263(g)","1091(a)","1091(d)","1233(b)","1233(d)","1092(c)(4)(H)"]
def riskInstructions (s : RiskClasses) : Option Directions :=
 if s.hedging1256e || (s.contracts==.all1256 && !s.identified1092a2) then none
 else some ⟨s.contracts==.some1256,s.designatedMixedByRegulation,s.ordinaryAndCapital,
  s.identified1092a2 && s.liabilitySubjectToSimilarRules && !s.secretaryPrescribesOtherwise,mandatory⟩
theorem categories_of_rules (s : RiskClasses) (v : Option Directions) :
 some (riskInstructions s)=some v ↔
 (v.isSome ↔ ¬s.hedging1256e ∧ (s.contracts=.all1256 → s.identified1092a2)) ∧
 ∀ a,v=some a → (a.allLegsUnderSection=true ↔ s.contracts=.some1256) ∧
     a.useRegulationsEvenOutside1256d4=s.designatedMixedByRegulation ∧
     a.specialTimingCharacter=s.ordinaryAndCapital ∧
     (a.liabilityAllocation=true ↔ s.identified1092a2 ∧ s.liabilitySubjectToSimilarRules ∧ ¬s.secretaryPrescribesOtherwise) ∧
     a.prescribedGuidance=mandatory := by
 cases v with
 | none=>simp [riskInstructions]
 | some d=>cases d;simp [riskInstructions];grind
end TaxLaw.ReplacementLaw
