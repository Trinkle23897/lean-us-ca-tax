import California.Enterprise

namespace California.Sourcing
open Lean

/-- For 2025. Measure consecutive days after considering permitted return
    visits. Maxima span every applicable taxable year. For a spouse verify
    both the other person's independent qualification and accompaniment.
    A failed safe harbor leaves the general residence question open. -/
structure Absence where
  domiciledHere : Bool
  employmentOrAccompanyingQualifiedSpouse : Bool
  consecutiveDays : Nat
  maxVisitsPerYear : Nat
  maxIntangibleIncomePerYear : Nat
  principalPurposeTaxAvoidance : Bool
  deriving FromJson, ToJson

-- RTC 17014
def outsideNontemporary (f : Absence) : Option Bool :=
  if f.domiciledHere && f.employmentOrAccompanyingQualifiedSpouse &&
    f.consecutiveDays ≥ 546 && f.maxVisitsPerYear ≤ 45 &&
    f.maxIntangibleIncomePerYear ≤ 200000 && !f.principalPurposeTaxAvoidance then
    some true else none

/-- Rebuttable. Failure to trigger a presumption does not determine residence. -/
-- RTC 17016
def presumedResident (moreThanNineMonths satisfactoryTemporaryEvidence : Bool) : Option Bool :=
  if moreThanNineMonths && !satisfactoryTemporaryEvidence then some true else none

/-- The purpose test and any federal-office rules must already be resolved. -/
-- RTC 17014
def ordinaryResident (inside domiciled residentAtDeparture temporary : Bool) : Option Bool :=
  if (inside && !temporary) || (!inside && temporary && (domiciled || residentAtDeparture))
  then some true else none

-- RTC 17015
def nonresident (finalDetermination : Option Bool) := finalDetermination.map Bool.not

/-- An eligible gain or loss from intangible property, without special
    sourcing, deferrals or partnership look-through. The trading test
    covers gains/profits from the activity and not other income. -/
-- RTC 17951 17952 17955
def intangible (amount : Int) (resident businessSitus localTradingProfit investmentException : Bool) :=
  if resident || (!investmentException && (businessSitus || localTradingProfit)) then amount else 0

-- RTC 17952.5
def qualifiedRetirement (taxable : Nat) (residentAtReceipt : Bool) :=
  if residentAtReceipt then taxable else 0

/-- One lot of employment income. Use the correct service period for that
    particular right. The time allocation method is a supplied determination
    under 18 CCR §17951-5 and FTB Publication 1004. -/
-- RTC 17951 17954
def wages (amount : Nat) (residentAtRecognition : Bool) (days : Enterprise.Factor) : Option Int :=
  if days.here > days.total then none
  else if residentAtRecognition then some amount else Enterprise.singleSales amount days

theorem safe_harbor_edges :
    outsideNontemporary ⟨true,true,546,45,200000,false⟩ = some true ∧
    outsideNontemporary ⟨true,true,546,46,200000,false⟩ = none ∧
    outsideNontemporary ⟨true,true,546,45,200001,false⟩ = none := by decide +kernel

theorem post_move :
    wages 100000 false ⟨700,1000⟩ = some 70000 ∧
    wages 100000 true ⟨700,1000⟩ = some 100000 ∧
    intangible 100000 false false false false = 0 := by decide +kernel

end California.Sourcing
