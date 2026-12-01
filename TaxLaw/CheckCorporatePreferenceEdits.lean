import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.CheckCorporateSeparateDuties
import TaxLaw.SnapshotForCorporations
import TaxLaw.StateCompanyComparison

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace PreferenceEdits

open ProtectedLaw (AMTReference Modification)

/-- One unit is the same fraction of a year throughout a schedule. The period
    attributed to 2025 reflects the applicable service or disposal convention. -/
structure Schedule where
  depreciableBasisCents : Nat
  periodUnits : Nat
  elapsedUnitsBefore2025 : Nat
  unitsFor2025 : Nat
  deriving Repr, ToJson, FromJson

structure Asset where
  placedInService : Nat
  residentialRentalElected24349_5 : Bool
  entireLifeIgnoring24354_2 : Option Schedule
  finalPre1990AMTBasisAndThenRemainingADS : Option Schedule
  deriving Repr, ToJson, FromJson

structure Allowance where
  numeratorCents : Nat
  denominator : Nat
  deriving Repr, ToJson, DecidableEq

def straight (s : Schedule) : Option Allowance :=
  if s.periodUnits == 0 then none else
    let charged := min s.unitsFor2025 (s.periodUnits - s.elapsedUnitsBefore2025)
    some ⟨s.depreciableBasisCents * charged, s.periodUnits⟩

def Delta (s : Schedule) (a : Allowance) :=
  0 < a.denominator ∧ a.denominator = s.periodUnits ∧
  a.numeratorCents = s.depreciableBasisCents *
     (min s.periodUnits (s.elapsedUnitsBefore2025 + s.unitsFor2025) - min s.periodUnits s.elapsedUnitsBefore2025)

theorem change_in_cumulative_recovery (s : Schedule) (a : Allowance) : straight s = some a ↔ Delta s a := by
  have t : min s.unitsFor2025 (s.periodUnits - s.elapsedUnitsBefore2025) =
      min s.periodUnits (s.elapsedUnitsBefore2025 + s.unitsFor2025) - min s.periodUnits s.elapsedUnitsBefore2025 := by
    omega
  cases a
  simp [straight,t,Delta]
  grind

inductive Treatment where
  | federalMethodRetained
  | straightFromService (amount : Allowance)
  | straightFromAMTBasis (amount : Allowance)
  deriving Repr, ToJson, DecidableEq

def assetCost (x : Asset) : Option Treatment :=
  match ProtectedLaw.recoveryOf (x.placedInService,x.residentialRentalElected24349_5) with
  | .normal => some .federalMethodRetained
  | .entireLifeStraightLine => (x.entireLifeIgnoring24354_2.bind straight).map .straightFromService
  | .year1989AMTBasisRemainingADS =>
      (x.finalPre1990AMTBasisAndThenRemainingADS.bind straight).map .straightFromAMTBasis

def RecoveryTerms (x : Asset) : Treatment → Prop
  | .federalMethodRetained =>
      x.residentialRentalElected24349_5 ∨ x.placedInService ≤ 1980 ∨ 1990 ≤ x.placedInService
  | .straightFromService a =>
      ¬x.residentialRentalElected24349_5 ∧ 1981 ≤ x.placedInService ∧ x.placedInService ≤ 1986 ∧
      ∃ s, x.entireLifeIgnoring24354_2 = some s ∧ Delta s a
  | .straightFromAMTBasis a =>
      ¬x.residentialRentalElected24349_5 ∧ 1987 ≤ x.placedInService ∧ x.placedInService ≤ 1989 ∧
      ∃ s, x.finalPre1990AMTBasisAndThenRemainingADS = some s ∧ Delta s a

theorem amount_from_proper_basis (x : Asset) (v : Treatment) : assetCost x = some v ↔ RecoveryTerms x v := by
  let pair := (x.placedInService,x.residentialRentalElected24349_5)
  have h := (ProtectedLaw.asset_year pair (ProtectedLaw.recoveryOf pair)).mp rfl
  have b (s : Option Schedule) (a : Allowance) :
      s.bind straight = some a ↔ ∃ r, s = some r ∧ Delta r a := by
    cases s <;> simp [change_in_cumulative_recovery]
  unfold pair at h
  cases k : ProtectedLaw.recoveryOf (x.placedInService,x.residentialRentalElected24349_5) <;>
    simp [k] at h <;> cases v <;>
      simp only [assetCost,k,RecoveryTerms,Option.map_eq_some_iff,b] <;> simp <;> grind

def building (cents : Nat) : Asset :=
  ⟨1987,false,none,some ⟨cents,37,35,1⟩⟩

theorem later_basis_and_disposal :
    assetCost (building 370000) = some (.straightFromAMTBasis ⟨370000,37⟩) ∧
    assetCost (building 740000) = some (.straightFromAMTBasis ⟨740000,37⟩) ∧
    assetCost {(building 740000) with placedInService := 1986} = none ∧
    straight ⟨36000,36,35,12⟩ = some ⟨36000,36⟩ ∧
    straight ⟨36000,36,36,12⟩ = some ⟨0,36⟩ := by decide +kernel

inductive EarningsItem where
  | localShare (earnings : Alt.Allocated)
  | property (record : Asset)
  | other (item : AMTReference)
  deriving Repr, ToJson, FromJson

inductive Applied where
  | californiaShare (earnings : Alt.CAEarnings)
  | recovery (applied : Treatment)
  | other (adjustment : Modification)
  deriving Repr, ToJson, DecidableEq

def localShareExample : Alt.Allocated := ⟨2,5,400000,20000,290000,18000,12000⟩
def share := established "核实本公司的加州分配、分摊比例" ProtectedLaw.local_first localShareExample
def depreciation := established "核实投用时可折旧基础和完整寿命，或 1990 年前期末 AMT 基础和当时剩余 ADS 期间"
  amount_from_proper_basis (building 370000)
def edits := established "" ProtectedLaw.deviations_from_2015 (.mining 1988)

def apply56 : EarningsItem → Outcome Applied
  | .localShare x => identified .californiaShare (share.run x)
  | .property p => identified .recovery (depreciation.run p)
  | .other q => identified .other (edits.run q)

def Earnings : EarningsItem → Outcome Applied → Prop
  | .localShare x => Assigned .californiaShare (share.law x)
  | .property p => Assigned .recovery (depreciation.law p)
  | .other q => Assigned .other (edits.law q)

theorem dated_treatment (x : EarningsItem) (y : Outcome Applied) :
    apply56 x = y ↔ Earnings x y := by
  cases x with
  | localShare a => exact assigned (share.agrees a) Applied.californiaShare y
  | property p => exact assigned (depreciation.agrees p) Applied.recovery y
  | other q => exact assigned (edits.agrees q) Applied.other y

def state56 := rule Earnings apply56 dated_treatment (.localShare localShareExample)

structure EarlierAssets where
  lots : List (Nat × Alt.OldProperty)
  privateActivityInterest : Nat
  deriving Repr, ToJson, FromJson

def earlyLots (x : EarlierAssets) :=
  (x.lots.filter (fun p => p.1 < 1987)).map Prod.snd

structure AddBack where
  interestPreference : Nat
  depreciationPreference : Nat
  deriving Repr, ToJson, DecidableEq

def oldItems (x : EarlierAssets) : AddBack :=
  ⟨0, MinimumLaw.adjustments57 (earlyLots x, x.privateActivityInterest)⟩

def Excess (p : Nat × Alt.OldProperty) :=
  if p.1 ≤ 1986 ∧ p.2.section1250cOnApril1_1970 then p.2.deductible - p.2.straightLine else 0

theorem per_property (x : EarlierAssets) (v : AddBack) :
    some (oldItems x) = some v ↔ v.interestPreference = 0 ∧
      v.depreciationPreference = (x.lots.map Excess).sum := by
  have h (ps : List (Nat × Alt.OldProperty)) :
      (((ps.filter (fun p => p.1 < 1987)).map Prod.snd).map Alt.oldExcess).sum =
      (ps.map Excess).sum := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      by_cases date : p.1 < 1987
      · have d : p.1 ≤ 1986 := by omega
        simp [Alt.oldExcess, Excess, date, d, -List.map_map, ih]
      · have d : ¬ p.1 ≤ 1986 := by omega
        simp [Excess, date, d, -List.map_map, ih]
  cases v
  simp [oldItems, MinimumLaw.adjustments57, Alt.statePreference, earlyLots, -List.map_map, h, eq_comm]

def preferenceExample : EarlierAssets :=
  ⟨[(1986,⟨true,130,20⟩),(1986,⟨true,40,160⟩),(1987,⟨true,130,20⟩)],900⟩

def state57 := established "" per_property preferenceExample

theorem allocation_before_floor :
    apply56 (.localShare localShareExample) =
      .ordinary (.californiaShare ⟨180000,134000,-12000,0⟩) ∧
    oldItems preferenceExample = ⟨0,110⟩ := by decide +kernel

end PreferenceEdits
end TaxLaw.CheckCorporate
