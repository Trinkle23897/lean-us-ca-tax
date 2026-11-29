import TaxLaw.FoundationExit

namespace TaxLaw.TaxExempt
open SourceReading Lean

inductive Excluded where
  | none | religious (trust : Bool) | supportedByExemptReligiousNontrust
  | regularSchool | substantialPublicSupport | medicalOrHospital
  deriving DecidableEq, Repr, ToJson, FromJson

def tested : Excluded → Bool
  | .none | .religious true => true
  | _ => false

structure Restricted where
  supplementalRatherThanCharitable : Bool
  category : Excluded
  dateStamp : Nat
  details : Transaction
  deriving Repr, ToJson, FromJson

def applies23736 (p : Restricted) :=
  tested p.category && (if p.supplementalRatherThanCharitable then
    p.dateStamp > 19601231 else p.dateStamp > 19510101)
def restricted (p : Restricted) :=
  related p.details.party && suspectWith p.supplementalRatherThanCharitable
    p.supplementalRatherThanCharitable p.details.event
def prohibitedFinding (s : Restricted) : Findings :=
  let p := s.details
  let adverse := applies23736 s && restricted s
  let d := if adverse then firstDenial p p.state else none
  let a := if adverse then firstReinstated p.state else none
  ⟨applies23736 s,adverse,d,a,d.any (· ≤ 2025) && !a.any (· ≤ 2025)⟩

def stateTested : Article "CA:23736" := ⟨direct (fun _ => true) tested⟩
def relatedParty : Article "CA:23736.1" :=
  ⟨direct (fun p => tested p.category) restricted⟩
def historicalLimits : Article "CA:23736.2" :=
  ⟨direct applies23736 (fun p => (prohibitedFinding p).denied2025)⟩
def noticeRule : Article "CA:23736.3" :=
  ⟨direct applies23736 (fun p => (prohibitedFinding p).fromYear)⟩
def futureYear : Article "CA:23736.4" :=
  ⟨direct applies23736 (fun p => (prohibitedFinding p).reinstatedFrom)⟩

structure Accumulated where
  subjectCharity : Bool
  unpaidAccumulatedIncome : Nat
  unreasonableSizeOrDuration : Bool
  substantialOutsideUse : Bool
  jeopardizingInvestment : Bool
def accumulatedDenial : Article "CA:23737" :=
  ⟨direct Accumulated.subjectCharity (fun c =>
    c.unpaidAccumulatedIncome > 0 &&
      (c.unreasonableSizeOrDuration || c.substantialOutsideUse || c.jeopardizingInvestment))⟩

def reviewCharity (p : Restricted) : Except String Cross := do
  -- Excludes old lease and same-plan borrowing rules. Require each status independently.
  let d := p.details
  let v ← examine d
  let date : California.Date := ⟨p.dateStamp/10000,p.dateStamp/100%100,p.dateStamp%100⟩
  if !date.valid || d.taxYearOfDeal != date.year || d.taxYearOfDeal < 2000 ||
     d.qualifyingEntity != (if p.supplementalRatherThanCharitable then .exempt501c17or18 else .neither)
     then throw "Use post-1999 calendar-year §23701d or n facts; verify class, date, legacy and same-plan exclusions."
  return ⟨v.federal,prohibitedFinding p⟩
def noteTaken (supplemental := false) (excluded := Excluded.none) : Restricted :=
  let account : PlanKind := if supplemental then .exempt501c17or18 else .neither
  ⟨supplemental,excluded,20230312,{acquired 25000 with qualifyingEntity := account}⟩
theorem state_certificate_differs :
    (prohibitedFinding (noteTaken false)).denied2025 ∧
    !(prohibitedFinding (noteTaken true)).denied2025 ∧
    (prohibitedFinding (noteTaken false (.religious true))).denied2025 ∧
    !(prohibitedFinding (noteTaken false (.religious false))).denied2025 := by decide +kernel
end TaxLaw.TaxExempt
