import TaxLaw.Incorporation
import TaxLaw.Retained

namespace TaxLaw.RetainedReading
open Evidence Retained

def number (phc : Bool) := if phc then "541" else "531"
def unscaled (phc : Bool) := if phc then "546" else "536"
def baseName (phc : Bool) :=
  if phc then "undistributed personal holding company income" else "accumulated taxable income"
def chargeName (phc : Bool) :=
  if phc then "personal holding company tax" else "accumulated earnings tax"
def sentence (phc : Bool) :=
  "In addition to other taxes imposed by this chapter, there is hereby imposed for each taxable year on the " ++
  baseName phc ++ (if phc then
    " (as defined in section 545) of every personal holding company (as defined in section 542) a "
   else " (as defined in section 535) of each corporation described in section 532, an ") ++
  chargeName phc ++ " equal to " ++ toString percentage ++ " percent of the " ++ baseName phc ++ "."

/-- Link the imposition section and the §443(b) exception to the same levy. -/
structure Duty where
  phc : Bool
  version : Anchor
  operativeBody : List (String × String)
  bar : Exclusion.Quoted
  imposedBy : version.key = "US:" ++ number phc
  text : operativeBody = [(version.key,sentence phc)]
  noScaling : bar.source.key = "US:" ++ unscaled phc ∧ bar.target.key = "US:443/b"
  tied : bar.rule.condition = "in the computation of the " ++ chargeName phc ++ " imposed by section " ++ number phc

structure Period where
  facts : Facts
  reviewedInput : validate facts = .ok ()
  actualIncomeBeforeNol : Int
  actualFederalAccrual : Nat

def ordinaryBase (holdingCompany : Bool) (x : Period) : Nat :=
  let nonannual := x.actualIncomeBeforeNol - x.actualFederalAccrual
  let f := x.facts
  if holdingCompany then (nonannual+f.other545-f.allowablePrecedingLoss545-f.dividendsPaid545).toNat
  else (nonannual+f.other535-f.capitalGainDeduction535-f.dividendsPaid535-credit f).toNat

def predicate (phc : Bool) (x : Period) :=
  if phc then thresholds x.facts else avoidance x.facts == some true
def overrides (phc : Bool) (x : Period) :=
  if phc then excepted x.facts.category else holding x.facts

def due (phc : Bool) (x : Period) :=
  let result := compute x.facts x.actualIncomeBeforeNol x.actualFederalAccrual
  if result.levy = (if phc then .holding else .accumulated) then result.exactCents else 0

theorem charging_branches (phc : Bool) (x : Period) :
    Rules.Clauses (predicate phc x) (overrides phc x)
      0 (20 * ordinaryBase phc x) 0 (due phc x) := by
  cases phc <;> cases test : thresholds x.facts <;>
    cases blocked : excepted x.facts.category <;> cases purpose : (avoidance x.facts == some true) <;>
    simp [Rules.Clauses,predicate,overrides,ordinaryBase,due,compute,classify,holding,cents,percentage,
      test,blocked,purpose]

theorem period_base (d : Duty) (x : Period) (taxable : predicate d.phc x)
    (allowed : overrides d.phc x = false) :
    d.bar.target.key = "US:443/b" ∧ due d.phc x = 20 * ordinaryBase d.phc x :=
  ⟨d.noScaling.2, (charging_branches d.phc x).2.1 taxable (by simp [allowed])⟩

def model (d : Duty) : Whole.Specification where
  Case := Period
  Effect := Nat
  applies := fun x => predicate d.phc x
  exception := fun x => overrides d.phc x
  outside := fun _ => 0
  ordinary := fun x => 20 * ordinaryBase d.phc x
  special := fun _ => 0

def draft (d : Duty) : Whole.Draft :=
  ⟨d.version,2025,model d,due d.phc,charging_branches d.phc⟩

end TaxLaw.RetainedReading
