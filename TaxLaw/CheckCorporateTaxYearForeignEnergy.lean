import TaxLaw.CheckCorporateSalesDates
import TaxLaw.ForeignEnergyExposure

namespace TaxLaw.CheckCorporate.ForeignEnergyLimits
open Lean StatutoryCheck
open California (Date)
open BusinessCreditsLaw (ForeignPosition SpecifiedGround capitalInfluence controlsEntity publicDebtRule)

structure Year where
  begins : Date
  ends : Date
  firstTaxYearAfterJuly4 : Bool
  groundsAtStart : List SpecifiedGround
  positionAtEnd : ForeignPosition
  previousPaymentToSpecifiedConfersControlOfThisAsset : Bool
  deriving Repr, ToJson, FromJson

def validYear (x : Year) :=
  salesYear x.begins && x.ends.valid && x.begins.stamp ≤ x.ends.stamp &&
    x.ends.stamp < x.begins.stamp + 10000 &&
    x.positionAtEnd.singleBps ≤ x.positionAtEnd.aggregateBps &&
    x.positionAtEnd.aggregateBps ≤ 10000 && x.positionAtEnd.debtBps ≤ 10000

def inYear (x : Year) (d : Date) := d.valid && x.begins.stamp ≤ d.stamp && d.stamp ≤ x.ends.stamp

def effective (x : Year) := decide (x.begins.stamp > 20250704)
def lists (x : Year) :=
  if x.firstTaxYearAfterJuly4 then x.groundsAtStart else x.positionAtEnd.grounds

def specified (x : Year) := controlsEntity x.positionAtEnd ||
  (lists x).any (fun g => [SpecifiedGround.ofConcern,.listedMilitary,.forcedLabor,.defense154].contains g)

def Specified (x : Year) :=
  controlsEntity x.positionAtEnd ∨ ∃ g ∈ lists x,
    g = .ofConcern ∨ g = .listedMilitary ∨ g = .forcedLabor ∨ g = .defense154

def Influenced (s : ForeignPosition) :=
  s.appointOfficer ∨ s.singleBps ≥ 2500 ∨ s.aggregateBps ≥ 4000 ∨
  s.debtBps > 1500 ∨ (s.debtBps = 1500 ∧ ¬publicDebtRule s)

theorem specified_entity (x : Year) : specified x ↔ Specified x := by
  simp [specified,Specified]

theorem debt_boundary (s : ForeignPosition) : capitalInfluence s ↔ Influenced s := by
  simp [capitalInfluence,BusinessCreditsLaw.excessiveForeignDebt, Influenced]
  grind

inductive Coverage where
  | nuclearOrFuel | carbon | componentOrCleanElectricity
  deriving DecidableEq

def barred (c : Coverage) (x : Year) :=
  effective x && (specified x ||
    ((c != Coverage.nuclearOrFuel || x.begins.stamp > 20270704) && capitalInfluence x.positionAtEnd) ||
    (c == .componentOrCleanElectricity && x.previousPaymentToSpecifiedConfersControlOfThisAsset))

def Barred (c : Coverage) (x : Year) :=
  x.begins.stamp ≥ 20250705 ∧
  (Specified x ∨ Influenced x.positionAtEnd ∧ (c ≠ .nuclearOrFuel ∨ x.begins.stamp ≥ 20270705) ∨
    x.previousPaymentToSpecifiedConfersControlOfThisAsset ∧ c = .componentOrCleanElectricity)

theorem scope (c : Coverage) (x : Year) : barred c x ↔ Barred c x := by
  simp [barred,Barred,effective,specified_entity,debt_boundary]
  grind

def fiscal : Year := ⟨⟨2025,8,1⟩,⟨2026,7,31⟩,true,[],{},false⟩
theorem financing_or_contract :
    let x := {fiscal with positionAtEnd := {debtBps := 1500}}
    barred .nuclearOrFuel x = false ∧ barred .carbon x = true ∧
    barred .carbon {fiscal with previousPaymentToSpecifiedConfersControlOfThisAsset := true} = false ∧
    barred .componentOrCleanElectricity {fiscal with previousPaymentToSpecifiedConfersControlOfThisAsset := true} = true := by
  decide +kernel

namespace Status

structure Result where
  listedGroundsTestedOn : Date
  foreignControlAndInfluenceTestedOn : Date
  specifiedForeign : Bool
  capitalOrOfficerInfluence : Bool
  influenceByAssetPayment : Bool
  prohibitedForThisAsset : Bool
  deriving Repr, DecidableEq, ToJson

def valid (x : Year) : Bool :=
  validYear x

def missing := "2025 tax period and proper share and debt basis"

def result (x : Year) : Result :=
  ⟨if x.firstTaxYearAfterJuly4 then x.begins else x.ends,x.ends,
    specified x,capitalInfluence x.positionAtEnd,x.previousPaymentToSpecifiedConfersControlOfThisAsset,
    specified x || capitalInfluence x.positionAtEnd || x.previousPaymentToSpecifiedConfersControlOfThisAsset⟩

def Terms (x : Year) (z : Result) : Prop :=
  (if x.firstTaxYearAfterJuly4 then z.listedGroundsTestedOn = x.begins else z.listedGroundsTestedOn = x.ends) ∧
  z.foreignControlAndInfluenceTestedOn = x.ends ∧
  (z.specifiedForeign ↔ Specified x) ∧ (z.capitalOrOfficerInfluence ↔ Influenced x.positionAtEnd) ∧
  z.influenceByAssetPayment = x.previousPaymentToSpecifiedConfersControlOfThisAsset ∧
  (z.prohibitedForThisAsset ↔ z.specifiedForeign ∨ z.capitalOrOfficerInfluence ∨ z.influenceByAssetPayment)

theorem effect (x : Year) (z : Result) : result x = z ↔ Terms x z := by
  cases z; simp [result,Terms,←specified_entity,←debt_boundary]; grind

def run (x : Year) :=
  requireFacts (valid x) missing
    (assess (effective x) false (result x))

def Law (x : Year) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination (x.begins.stamp ≥ 20250705) False (Terms x) y) y

theorem agrees (x : Year) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp [effective]; omega) (by simp) (effect x) y

def regime : Rule := rule Law run agrees {fiscal with groundsAtStart := [.ofConcern]}


end Status


namespace Capture

structure Facts where
  owner : Year
  firstServiceFacilityAndEquipment : Date
  capture : Date
  directAir : Bool
  disposalOnlyTons : Nat
  qualifiedRecoveryOrUtilizationTons : Nat
  laborEnhancement : Bool
  deriving Repr, ToJson, FromJson

def valid (x : Facts) : Bool :=
  validYear x.owner && inYear x.owner x.capture && x.firstServiceFacilityAndEquipment.valid &&
    x.firstServiceFacilityAndEquipment.year ≥ 2024 && x.firstServiceFacilityAndEquipment.stamp ≤ x.capture.stamp

def missing := "One new 2024+ facility and equipment with a common service date, and capture within the 2025-start taxable year"

def result (x : Facts) : Nat :=
  let first := if x.directAir then 36 else 17
  let second := if x.firstServiceFacilityAndEquipment.stamp > 20250704 then first
    else if x.directAir then 26 else 12
  (first*x.disposalOnlyTons + second*x.qualifiedRecoveryOrUtilizationTons) * (if x.laborEnhancement then 5 else 1)

def Terms (x : Facts) (z : Nat) : Prop :=
  let first := if x.directAir then 36 else 17
  let multiplier := if x.laborEnhancement then 5 else 1
  let adjustment := if x.firstServiceFacilityAndEquipment.stamp ≤ 20250704
      then x.qualifiedRecoveryOrUtilizationTons * (if x.directAir then 10 else 5) else 0
  z + multiplier * adjustment =
    multiplier * first * (x.disposalOnlyTons + x.qualifiedRecoveryOrUtilizationTons)

theorem effect (x : Facts) (z : Nat) : result x = z ↔ Terms x z := by
  unfold Terms result
  cases h : x.directAir <;> cases w : x.laborEnhancement <;> simp <;> grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess (!barred .carbon x.owner) (x.firstServiceFacilityAndEquipment.stamp > 20250704) (result x))

def Law (x : Facts) (y : Outcome Nat) :=
  Supported (valid x) missing
    (Determination (¬Barred .carbon x.owner) (x.firstServiceFacilityAndEquipment.stamp > 20250704) (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Nat) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp [←scope]) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨fiscal,⟨2025,7,5⟩,⟨2025,11,1⟩,true,10000,2000,true⟩
theorem service_cliff :
    let x : Facts := ⟨fiscal,⟨2025,7,4⟩,⟨2025,9,1⟩,true,0,2000,false⟩
    run x = .ordinary 52000 ∧
    run {x with firstServiceFacilityAndEquipment := ⟨2025,7,5⟩} = .special 72000 := by decide +kernel

end Capture


namespace ExistingProduction

structure Facts where
  owner : Year
  service : Date
  ownsEligiblePlantNot45J : Bool
  kwhSoldToUnrelatedIn2025 : Nat
  includibleReceiptsInCents : Nat
  meetsWages : Bool
  deriving Repr, ToJson, FromJson

def valid (x : Facts) : Bool :=
  validYear x.owner && x.service.valid

def missing := "Original service date and tax year with 2025 electricity sales"

def result (x : Facts) : Nat :=
  let k := x.kwhSoldToUnrelatedIn2025
  let excess := 10*x.includibleReceiptsInCents - 26*k
  let gross := 300*k
  (gross - 16*excess) * (if x.meetsWages then 5 else 1)

def Terms (x : Facts) (z : Nat) : Prop :=
  let rate := if x.meetsWages then 5 else 1
  let maxCredit := x.kwhSoldToUnrelatedIn2025 * 300
  let reduction := min maxCredit (16 * (x.includibleReceiptsInCents * 10 - x.kwhSoldToUnrelatedIn2025 * 26))
  z + reduction*rate = maxCredit*rate

theorem effect (x : Facts) (z : Nat) : result x = z ↔ Terms x z := by
  cases h : x.meetsWages <;> simp [result,Terms,h] <;> omega

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess (x.service.stamp < 20220816 && x.ownsEligiblePlantNot45J && !barred .nuclearOrFuel x.owner) x.meetsWages (result x))

def Law (x : Facts) (y : Outcome Nat) :=
  Supported (valid x) missing
    (Determination (¬Barred .nuclearOrFuel x.owner ∧ x.ownsEligiblePlantNot45J ∧ x.service.stamp < 20220816) x.meetsWages (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Nat) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp [←scope]; grind) Iff.rfl (effect x) y

def regime : Rule := rule Law run agrees ⟨fiscal,⟨2010,1,1⟩,true,100000,300000,true⟩


end ExistingProduction

end TaxLaw.CheckCorporate.ForeignEnergyLimits
