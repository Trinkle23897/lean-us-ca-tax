import TaxLaw.CorporateMethodChoices
namespace TaxLaw.ExpenseLaw
open Lean
open Machine (Vines ForecastSection)
deriving instance Repr, ToJson, FromJson for Vines, ForecastSection

/-- Duty to obtain *and retain* the statutory certificate when
    claiming the deduction. Vines.writtenIndependentCertificate
    includes an authorized commissioner/adviser alternative. -/
structure VineEffect where
  years : Nat
  mustKeepRestorationCertificate : Bool
  certificateObtained : Bool
  deriving DecidableEq, Repr, ToJson

def replacement (corp : Bool) (x : Vines) : Option VineEffect :=
 if Machine.vineyard {x with writtenIndependentCertificate:=true} then
   some ⟨if x.ads && (!corp || x.election263A) then 10 else 5,true,Machine.vineyard x⟩
 else none

def ClaimingReplacement (corp : Bool) (x : Vines) (v : VineEffect) :=
  x.replacedInCaliforniaVineyard ∧
  ((x.year≥1992 ∧ x.causedByPhylloxera) ∨ (x.year≥1997 ∧ x.causedByPierce)) ∧
  ((x.ads ∧ (corp → x.election263A) ∧ v.years=10) ∨
    ((¬x.ads ∨ (corp ∧ ¬x.election263A)) ∧ v.years=5)) ∧
   v.mustKeepRestorationCertificate ∧ v.certificateObtained=x.writtenIndependentCertificate

theorem retain_vine_evidence (caCompany : Bool) (x : Vines) (v : VineEffect) :
   replacement caCompany x = some v ↔ ClaimingReplacement caCompany x v := by
  obtain ⟨a,b,c⟩ := v
  simp [replacement,ClaimingReplacement,Machine.vineyard];grind

def vineyardIn (year : Nat) : Vines := ⟨true,year,false,true,false,true,false⟩

inductive Revision where
 | disapply | interest19521 | procedureExcept19136 | procedureExceptArticle2And19142through19150
 | reject13204a | netTax17039 | termination2007
 | localDepreciation | classLifeRange | reject13202a
 deriving Repr, DecidableEq, ToJson

def forecast (corp : Bool) : ForecastSection → Option Revision
 | .interest => some .interest19521
 | .procedure => some (if corp then .procedureExceptArticle2And19142through19150 else .procedureExcept19136)
 | .distribution | .participations => some .disapply
 | .geological => if corp then none else some .disapply

theorem forecasting_substitutions (corp : Bool) (x : ForecastSection) (v : Revision) :
  forecast corp x=some v ↔
     (x=.interest ∧ v=.interest19521) ∨
     (x=.procedure ∧ ((corp ∧ v=.procedureExceptArticle2And19142through19150) ∨
                              (¬corp ∧ v=.procedureExcept19136))) ∨
     ((x=.distribution ∨ x=.participations ∨ (x=.geological ∧ ¬corp)) ∧ v=.disapply) := by
  cases x <;> cases corp <;> simp [forecast,eq_comm]

def exceptions168 : List (List String) :=
  [["b","3","G"],["e","3","B","vii"],["e","3","B","viii"],["e","3","E","vii"],
   ["e","6"],["g","1","F"],["g","1","G"],["g","8"],["j"],["k"],["l"],["m"]]

/-- A point in §168 at the state conformity date. Tax wording
    means the precise phrase "tax imposed by this chapter".
    More specific exclusions precede the general substitution. -/
structure Point168 where
  path : List String
  particular13204aAmendment : Bool
  terminationDate : Bool
  taxWording : Bool
  deriving Repr, ToJson, FromJson

def substitute168 (s : Point168) : Option Revision :=
 if exceptions168.any (·.isPrefixOf s.path) then some .disapply
 else if s.particular13204aAmendment && (["g","2","C"].isPrefixOf s.path ||
           ["g","3","B"].isPrefixOf s.path) then some .reject13204a
 else if s.terminationDate && s.path==["i","15","D"] then some .termination2007
 else if s.taxWording then some .netTax17039 else none

def Modification168 (s : Point168) (v : Revision) :=
 let denied := ∃ a∈exceptions168, a <+: s.path
 let prior := s.particular13204aAmendment ∧ (["g","2","C"] <+: s.path ∨ ["g","3","B"] <+: s.path)
 let endDate := s.terminationDate ∧ s.path=["i","15","D"]
 (denied ∧ v=.disapply) ∨ (¬denied ∧
   (prior ∧ v=.reject13204a ∨ ¬prior ∧
    (endDate ∧ v=.termination2007 ∨ ¬endDate ∧ s.taxWording ∧ v=.netTax17039)))

theorem specific_before_general (x : Point168) (v : Revision) :
    substitute168 x=some v ↔ Modification168 x v := by
  have flags : exceptions168.any (·.isPrefixOf x.path) ↔
       ∃ a∈exceptions168, a <+: x.path := by simp
  by_cases h : exceptions168.any (·.isPrefixOf x.path) <;>
    simp only [substitute168,Modification168,←flags,h] <;> simp <;> grind

def sub168 (path : List String) : Point168 := ⟨path,true,true,false⟩
end TaxLaw.ExpenseLaw
