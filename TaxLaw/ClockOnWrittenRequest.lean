import TaxLaw.ReadingEveryParagraph
import TaxLaw.FailureToDisclose
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

inductive ProductionDay where
 | supplied | missing | reasonableCause
 deriving Repr,ToJson,FromJson,DecidableEq

structure RequestClock where
  writtenRequest : Option Date
  officialExtensionThrough : Option Date
  closedDays : List Date
  -- One entry for each consecutive calendar day AFTER the request.
  -- Use the legally effective production day, including applicable mailing rules.
  days : List ProductionDay
  deriving Repr,ToJson,FromJson

structure DaysPending where
  through : Date
  business : Nat
  charged : Nat
  excused : Nat
  produced : Bool
  deriving Repr,DecidableEq,ToJson

def advanceRequest (holidays : List Date) (extensionThrough : Option Date)
    (c : DaysPending) (s : ProductionDay) : DaysPending :=
  let d := California.Statute.plusDays 1 c.through
  let starts := c.business ≥ 20 && extensionThrough.all (·.stamp < d.stamp)
  let produced := c.produced || s == .supplied
  let late := starts && !produced
  ⟨d,c.business + (if Secured.openDay holidays d then 1 else 0),
      c.charged + (if late && s == .missing then 1 else 0),
      c.excused + (if late && s == .reasonableCause then 1 else 0),produced⟩

def countOnRequest (x : RequestClock) : Option DaysPending := do
  let requested ← x.writtenRequest
  if !(requested.valid && x.closedDays.all (·.valid) && x.officialExtensionThrough.all (·.valid))
  then none
  else some (x.days.foldl (advanceRequest x.closedDays x.officialExtensionThrough) ⟨requested,0,0,0,false⟩)

theorem before_twentieth (holidays : List Date) (e : Option Date) (c : DaysPending)
    (s : ProductionDay) (h : c.business < 20) :
    (advanceRequest holidays e c s).charged=c.charged := by
  simp [advanceRequest,Nat.not_le.mpr h]

theorem cause_excuses_day (holidays : List Date) (e : Option Date) (c : DaysPending) :
    (advanceRequest holidays e c .reasonableCause).charged=c.charged := by
  simp [advanceRequest]

-- 20 business days through Friday, August 29. Two weekend days plus
-- Labor Day follow. Show reasonable cause for the first weekend day only.
def augustDemand : RequestClock :=
 ⟨some ⟨2025,8,1⟩,none,[⟨2025,9,1⟩],
     List.replicate 28 .missing ++ [.reasonableCause,.missing,.missing]⟩

theorem late_weekend :
  countOnRequest augustDemand=some ⟨⟨2025,9,1⟩,20,2,1,false⟩ := by decide +kernel
end TaxLaw.HouseholdCreditsLaw
