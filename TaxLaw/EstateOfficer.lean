import TaxLaw.EstateJurisdiction
import TaxLaw.Generations
namespace TaxLaw.LiteralLaw
open Lean
structure PersonalOffice where
  person : Nat
  executorOrAdministrator : Bool
  appointed : Bool
  qualified : Bool
  actingInsideUnitedStates : Bool
  deriving Repr,ToJson,FromJson
def estateOffice (p : PersonalOffice) := p.executorOrAdministrator && p.appointed && p.qualified && p.actingInsideUnitedStates
structure Representative where
  enquiryInTitle26ConnectedToChapter11EstateTax : Bool
  people : List PersonalOffice
  person : Nat
  hasActualPossession : Bool
  hasConstructivePossession : Bool
  chapter11TaxImposed : Bool
  deriving Repr,ToJson,FromJson
def officeFinding (r : Representative) : GST.Executor :=
  ⟨r.people.any (fun z => z.executorOrAdministrator && z.person == r.person),
    r.people.any estateOffice,r.hasActualPossession || r.hasConstructivePossession⟩
def AppointedHere (r : Representative) :=
   ∃ p ∈ r.people, p.executorOrAdministrator ∧ p.appointed ∧ p.qualified ∧ p.actingInsideUnitedStates
def AsExecutor (r : Representative) :=
   (AppointedHere r ∧ ∃ p ∈ r.people, p.executorOrAdministrator ∧ p.person = r.person) ∨
   (¬AppointedHere r ∧ (r.hasActualPossession ∨ r.hasConstructivePossession))
theorem fallback_possession (r : Representative) :
    GST.administers (officeFinding r) ↔ AsExecutor r := by
  have yes : r.people.any estateOffice ↔ AppointedHere r := by simp [estateOffice,AppointedHere,and_assoc]
  unfold GST.administers officeFinding;dsimp only
  by_cases h : r.people.any estateOffice <;> simp [AsExecutor,←yes,h]
inductive EstateDuty where
  | outsideEstateTaxUse | determined (executor responsibleForEstateTax : Bool)
  deriving DecidableEq,Repr,ToJson
def estateDuty (q : Representative) : EstateDuty :=
  let a := GST.administers (officeFinding q)
  if q.enquiryInTitle26ConnectedToChapter11EstateTax then .determined a (a && q.chapter11TaxImposed)
    else .outsideEstateTaxUse
def DutyTerms (x : Representative) : EstateDuty → Prop
  | .outsideEstateTaxUse => ¬x.enquiryInTitle26ConnectedToChapter11EstateTax
  | .determined exec owes => x.enquiryInTitle26ConnectedToChapter11EstateTax ∧
     (exec ↔ AsExecutor x) ∧ (owes ↔ exec ∧ x.chapter11TaxImposed)
theorem who_pays (x : Representative) (y : EstateDuty) : estateDuty x = y ↔ DutyTerms x y := by
  cases y <;> cases h : x.enquiryInTitle26ConnectedToChapter11EstateTax <;>
    simp [estateDuty,DutyTerms,h,←fallback_possession];grind
end TaxLaw.LiteralLaw
