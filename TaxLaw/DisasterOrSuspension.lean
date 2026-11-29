import TaxLaw.ElectingBefore
namespace TaxLaw.DamageLaw
open Lean
open Disaster
deriving instance ToJson,FromJson,Repr for CAElection
structure StateLoss where
 claim : CAElection
 disasterYear : Nat
 uncompensatedWhenClaimed : Nat
 asOfYYYYMMDD : Nat
 testedLimitationSection : String
 deriving Repr,FromJson,ToJson
structure Local where
 governorPathApplies : Bool
 priorYearAndCeiling : Option (Nat × Nat)
 preventDiminutionOfAttributableNOL : Bool
 deriving Repr,ToJson,DecidableEq
def electedLocally (company : Bool) (s : StateLoss) : Local :=
 let c:=caEffect company s.claim
 let a:=applicable s.claim && s.asOfYYYYMMDD<c.repeal
 let e:Election:=⟨a,c.priorYearElectionInTimeDespite18572,s.disasterYear,s.claim.resultingLoss,s.uncompensatedWhenClaimed⟩
 ⟨a,earlier e,a && s.testedLimitationSection != toString c.exceptNOLSection && c.protectAttributableNOLFromCurtailment⟩
theorem separate_cutoffs (company : Bool) (s : StateLoss) (v : Local) :
 some (electedLocally company s)=some v ↔
 (v.governorPathApplies ↔ s.asOfYYYYMMDD<20291201 ∧ s.claim.governorDeclaredLocalCAEmergency ∧
   2014≤s.claim.startYear ∧ s.claim.startYear≤2028) ∧
 (v.preventDiminutionOfAttributableNOL ↔ v.governorPathApplies ∧
    s.testedLimitationSection≠toString (if company then 24416 else 17276 : Nat) ∧ ¬s.claim.speciallyOverridesNOLProtection) ∧
 v.priorYearAndCeiling=
   (if v.governorPathApplies ∧
      ∃ t,s.claim.validElectionReturnOrAmendmentDay=some t ∧ t≤s.claim.extendedDueDayForDisasterYear
    then some (s.disasterYear-1,min s.claim.resultingLoss s.uncompensatedWhenClaimed) else none) := by
 cases v;cases g:s.claim.validElectionReturnOrAmendmentDay <;>
 simp [electedLocally,caEffect,applicable,earlier,g] <;> grind
-- §17207.14(d) reports a count of taxpayers granted a
-- deduction under either section. IDs here are synthetic.
structure Disclosures where
 year : Nat
 individualAllowed : List Nat
 companyAllowed : List Nat
 deriving Repr,FromJson,ToJson
def legislativeCount (x : Disclosures) :=
 if 2025≤x.year && x.year≤2029 then
   some (x.year*10000+501,(x.individualAllowed++x.companyAllowed).eraseDups.length)
 else none
theorem annual_disclosure (x : Disclosures) (v : Option (Nat × Nat)) :
 some (legislativeCount x)=some v ↔
 if x.year<2025 ∨ 2029<x.year then v=none else
 v=some (x.year*10000+501,(x.individualAllowed++x.companyAllowed).eraseDups.length) := by
 simp [legislativeCount];grind
def currentClaim (company : Bool) (day : Nat) : StateLoss :=
 ⟨⟨2025,true,40000,some (20261000+day),20261015,false⟩,2025,33000,20261101,
   if company then "24416.24" else "17276.24"⟩
end TaxLaw.DamageLaw
