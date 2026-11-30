import TaxLaw.TransferClosesYear
import TaxLaw.CorporateTransferRoutes
import TaxLaw.IssuerTaxablePeriods

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open EnterpriseLaw (MeasuringYear annualPeriod)

inductive SuccessionRoute where
  | liquidation
  | reorganization (kind : Reorg.Kind) (transaction : TransferStructure)
  deriving Repr, ToJson, FromJson
def event381 : SuccessionRoute → Reorg.Succession
  | .liquidation => .corporateLiquidation332
  | .reorganization k t => .transfer361 k t.substantiallyAllAcquired
      t.distributedAllIncludingPermittedLiquidatingCreditorTransfers
def succeeds381 : SuccessionRoute → Option Bool
  | .liquidation => some true
  | .reorganization k t => do
    guard (t.test == .ordinary)
    let yes ← route368 t k
    return yes && Reorg.succeeds (event381 (.reorganization k t))

-- If the nominated route fails, a different qualifying route can
-- affect year closing as well as carries. Request that route before
-- booking zero succession.
def possibleOther381 : SuccessionRoute → Bool
  | .liquidation => false
  | .reorganization k t => [Reorg.Kind.mergerA,.assetsC,.controlledD,.changeF,.courtG].any
      (fun other => k != other && succeeds381 (.reorganization other t) != some false)

structure SuccessionFacts where
  via : SuccessionRoute
  -- Findings as to §§332 or 361 apart from the form test, the
  -- acquiring corporation under Reg. §1.381(a)-1 and other exclusions.
  assetExchangeOtherwiseQualifies : Bool
  domesticNoSpecialClose : Bool
  predecessorYear : MeasuringYear
  industry : Franchise.Industry
  completed : Date
  alternativeDate : Option Date := none
  electionEffectiveAndOnlyLiquidatingThereafter : Bool := false
  items38 : List Nat := []
  items53 : List Nat := []
  part11Credits : List Nat := []
  deriving Repr, ToJson, FromJson
def transferred381 (x : SuccessionFacts) : CompanyGroupLaw.TransferYear :=
  ⟨event381 x.via,x.predecessorYear.ends,x.completed,x.alternativeDate,
    x.electionEffectiveAndOnlyLiquidatingThereafter,x.industry,x.items38++x.items53,x.part11Credits⟩
def actual381 (x : SuccessionFacts) := CompanyGroupLaw.dateOfTransfer (transferred381 x)
def inherits381 (x : SuccessionFacts) : Option (Option CompanyGroupLaw.SuccessionDate) := do
  if !x.assetExchangeOtherwiseQualifies then return none
  let qualifies ← succeeds381 x.via
  if !qualifies then
    guard (!possibleOther381 x.via)
    return none
  guard (x.domesticNoSpecialClose && annualPeriod x.predecessorYear &&
    x.predecessorYear.begins.stamp ≤ (actual381 x).stamp && (actual381 x).stamp ≤ x.predecessorYear.ends.stamp)
  CompanyGroupLaw.closeAtTransfer (transferred381 x)

structure TransferBill where
  taxableInShortPeriod : Nat
  section23153Minimum : Nat
  doingBusinessAndSubjectToNetMeasure : Bool
  deriving Repr, ToJson, FromJson
def regularOnClose (x : SuccessionFacts) (b : TransferBill) : Option Nat := do
  let y ← (inherits381 x).join
  guard y.stateShortYearRule.isSome
  let last ← y.forcedClose
  let first := x.predecessorYear.begins
  guard (first.year == 2025 && b.doingBusinessAndSubjectToNetMeasure)
  let terms : EnterpriseLaw.MeasureCase :=
    ⟨⟨x.industry,false⟩,true,false,false,⟨first,last⟩,⟨2025,false,true,false⟩,true,
      ⟨0,b.taxableInShortPeriod,0,b.section23153Minimum⟩⟩
  let result ← billBy x.industry (x.industry == .operating) terms
  return result.regularIncludingMinimum

-- A transfer on the last day leaves zero eligible days in that
-- year. In the next year all days are after the transfer.
def calendarDays381 (t : MeasuringYear) := civilDay t.ends+1-civilDay t.begins
def subsequentDays (x : SuccessionFacts) (t : MeasuringYear) :=
  if Reorg.formOnly (event381 x.via) then calendarDays381 t
  else min (calendarDays381 t) (civilDay t.ends-civilDay (actual381 x))
def validSuccessorYear (x : SuccessionFacts) (t : MeasuringYear) :=
  annualPeriod t && (actual381 x).valid && (actual381 x).stamp ≤ t.ends.stamp &&
    civilDay t.begins ≤ civilDay (actual381 x)+1
def firstYearCapacity (x : SuccessionFacts) (t : MeasuringYear) (base : Nat) :=
  if (inherits381 x).join.isSome && validSuccessorYear x t then
    min base (DRD.ratio (subsequentDays x t) (calendarDays381 t) base) else 0
theorem disposition_days_cannot_exceed_year (x : SuccessionFacts) (t : MeasuringYear) :
    subsequentDays x t ≤ calendarDays381 t := by
  unfold subsequentDays
  split <;> omega

def middleTransfer (via : SuccessionRoute) : SuccessionFacts :=
  ⟨via,true,true,EnterpriseLaw.calendar25,.operating,⟨2025,12,31⟩,some ⟨2025,6,30⟩,true,
   [1000],[2000],[500,200]⟩
def closingC (cash : Nat) := middleTransfer (.reorganization .assetsC (cashC cash 200000))
def changeOfForm := middleTransfer (.reorganization .changeF
  {portfolio := {classifiedBeforeTransaction := true}, regulatoryConditionsAndContinuityMet := true,
    mereFormChange := true})
def closingCharge : TransferBill := ⟨100000,800,true⟩
theorem year_end_is_strict :
    let endYear := {closingC 0 with electionEffectiveAndOnlyLiquidatingThereafter := false}
    firstYearCapacity (closingC 0) EnterpriseLaw.calendar25 365000 = 184000 ∧
    firstYearCapacity endYear EnterpriseLaw.calendar25 365000 = 0 ∧
    firstYearCapacity endYear ⟨⟨2026,1,1⟩,⟨2026,12,31⟩⟩ 365000 = 365000 ∧
    firstYearCapacity changeOfForm EnterpriseLaw.calendar25 365000 = 365000 :=
  by decide +kernel
theorem either_industry_short_year :
    regularOnClose (closingC 0) closingCharge = some 8840 ∧
    regularOnClose {closingC 0 with industry := .bank} closingCharge = some 10840 ∧
    regularOnClose {closingC 0 with industry := .financing} closingCharge = some 10840 ∧
    regularOnClose changeOfForm closingCharge = none := by decide +kernel
theorem overlap_requires_successor_route :
    inherits381 (middleTransfer (.reorganization .assetsC (controlOverlap 5000))) = none ∧
    (inherits381 (middleTransfer (.reorganization .controlledD (controlOverlap 5000)))).join.isSome :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
