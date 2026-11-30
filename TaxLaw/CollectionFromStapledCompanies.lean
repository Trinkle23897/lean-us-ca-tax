import TaxLaw.TransferOfLinkedInterests

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

-- Reg. §1.269B-1(f). A shareholder's direct votes can trigger
-- assessment on one day. The cap uses relative stock VALUE on
-- every day of the tax year, including sub-10% holding days.
structure DirectOwnershipPeriod where
  days : Nat
  equity : Elections.Holding
  deriving Repr, FromJson, ToJson
def shareholder269B (h : DirectOwnershipPeriod) :=
  10*h.equity.votes.owned ≥ h.equity.votes.total || 10*h.equity.value.owned ≥ h.equity.value.total
def effectiveDays (h : DirectOwnershipPeriod) : Rat :=
  (h.days:Rat)*h.equity.value.owned/h.equity.value.total
structure StapleDemand where
  issued : Date
  due : Date
  deriving Repr, FromJson, ToJson
structure StapleAssessment where
  period : EnterpriseLaw.MeasuringYear
  assessed : Date
  now : Date
  totalIncludingInterestAndAdditions : Nat
  alreadyCollected : Nat
  fromShareholder : Nat
  directStock : List DirectOwnershipPeriod
  onForeign : Option StapleDemand := none
  onDomestic : Option StapleDemand := none
  onShareholder : Option StapleDemand := none
  taxPeriodStatusProperAssessmentValidDemandsAndContinuingDefault : Bool
  deriving Repr, FromJson, ToJson
def validStapleDemand (x : StapleAssessment) (n : StapleDemand) :=
  n.issued.valid && n.due.valid && n.issued.stamp ≤ n.due.stamp &&
    x.assessed.stamp ≤ n.issued.stamp && n.issued.stamp ≤ x.now.stamp
def followDefault (first second : Option StapleDemand) :=
  second.any (fun b => first.any (fun a => a.due.stamp < b.issued.stamp))
def assessmentDays (x : StapleAssessment) := civilDay x.period.ends+1-civilDay x.period.begins
def assessedDirectly (x : StapleAssessment) :=
  x.taxPeriodStatusProperAssessmentValidDemandsAndContinuingDefault &&
  EnterpriseLaw.annualPeriod x.period && x.period.begins.year == 2025 &&
  x.assessed.valid && x.now.valid && x.assessed.stamp ≤ x.now.stamp &&
  x.fromShareholder ≤ x.alreadyCollected && x.alreadyCollected ≤ x.totalIncludingInterestAndAdditions &&
  (x.directStock.map (·.days)).sum == assessmentDays x &&
  x.directStock.all (fun h => h.days > 0 && h.equity.votes.valid && h.equity.value.valid) &&
  [x.onForeign,x.onDomestic,x.onShareholder].all (fun n => n.all (validStapleDemand x))
def shareholderCap269B (x : StapleAssessment) : Rat :=
  if x.directStock.any shareholder269B then
    (x.totalIncludingInterestAndAdditions:Rat) * (x.directStock.map effectiveDays).sum / assessmentDays x
  else 0
def collectStaple (domesticForTaxYear : Bool) (x : StapleAssessment) : Option (Nat × Rat) := do
  guard (assessedDirectly x)
  let domestic := if domesticForTaxYear && followDefault x.onForeign x.onDomestic
    then x.totalIncludingInterestAndAdditions-x.alreadyCollected else 0
  let cap := max 0 (shareholderCap269B x-x.fromShareholder)
  return (domestic,if followDefault x.onDomestic x.onShareholder then min (domestic:Rat) cap else 0)

def finalDayVote (n : Nat) : StapleAssessment :=
  let demand := fun month => some (StapleDemand.mk ⟨2026,month,1⟩ ⟨2026,month,18⟩)
  ⟨EnterpriseLaw.calendar25,⟨2026,5,5⟩,⟨2026,8,26⟩,365000,65000,40,
    [⟨364,⟨⟨5,100⟩,⟨5,100⟩⟩⟩,⟨1,⟨⟨n,100⟩,⟨9,100⟩⟩⟩],demand 6,demand 7,demand 8,true⟩
theorem shareholder_cap_uses_all_days :
    collectStaple true (finalDayVote 10) = some (300000,18250) ∧
    collectStaple true {finalDayVote 9 with fromShareholder := 0} = some (300000,0) ∧
    collectStaple true {finalDayVote 10 with alreadyCollected := 356000} = some (9000,9000) ∧
    collectStaple true {finalDayVote 10 with onDomestic := none,fromShareholder := 0} = some (0,0) :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
