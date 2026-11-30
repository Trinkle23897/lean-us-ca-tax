import TaxLaw.FamilyDetermination
import TaxLaw.RateRuling

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open TaxCode.Individual (Filing)

def signedLine (b : Bool) (n : Int) : EstimateLine := [clause b False (.signedDollars n)]

-- The taxable income of a part-year or nonresident return can differ
-- from the all-resident base used to determine its effective rate.
structure StateRateProof where
  filing : Filing
  taxpayerIsEstateTrustOrCommonFund : Bool
  taxableAllResidentHistory : Nat
  nonresidentOrPartYear : Option Taxable.DualSource
  childTax : Option Taxable.FamilyTax
  election : Option Taxable.Election
  yearForIndex : Nat
  priorBracketDollars : Nat
  changeJuneToJuneBps : Int
  deriving Repr, ToJson, FromJson

def individualStateBase (x : StateRateProof) :=
  x.nonresidentOrPartYear.map (fun q => (Taxable.columnsCA q).2.1.toNat)

def applicableRate (x : StateRateProof) :=
  if x.taxpayerIsEstateTrustOrCommonFund then
    Assess.rateDecision (.trustEstateCommonFund x.taxableAllResidentHistory)
  else Assess.rateDecision (.individual x.filing x.taxableAllResidentHistory (individualStateBase x))

def regularState (x : StateRateProof) : Option Int := do
  guard (x.yearForIndex == 2025)
  guard (x.nonresidentOrPartYear.all (fun q =>
    !x.taxpayerIsEstateTrustOrCommonFund && q.worldWithAllResidentHistory.toNat == x.taxableAllResidentHistory))
  let .regularDollars v ← applicableRate x | none
  return v

def stateRatePlan (x : StateRateProof) : Plan Effect :=
  let amount := regularState x
  let ok := amount.isSome
  let home := ok && !x.taxpayerIsEstateTrustOrCommonFund && x.nonresidentOrPartYear.isNone
  let move := ok && x.nonresidentOrPartYear.isSome
  let head := x.filing == .hoh
  let inc := x.nonresidentOrPartYear.getD ⟨0,0,0,0,0,0⟩
  let total := amount.getD 0
  let base := x.taxableAllResidentHistory
  let hasIndex := decide (x.yearForIndex≥1988)
  let update := hasIndex && x.changeJuneToJuneBps≥ -10000 &&
    (x.yearForIndex != 2025 || x.changeJuneToJuneBps == 300)
  let uplift := Assess.shift x.yearForIndex
  let minor := if ok then x.childTax.map Taxable.allocation else none
  let parent := if ok then x.election.bind (Taxable.elect true) else none
  ⟨"17041",[
    baseLine (home && !head) base ++ missingEstimate (!ok) "Review the tax year and both taxable-income columns.",
    signedLine (home && !head) total,
    taxLine (!head && uplift>0) "Add 0.25 percentage points to the base rates for the historical year.",
    baseLine (move && !head) ((individualStateBase x).getD 0),
    signedLine (move && !head) total,
    baseLine (home && head) base,
    signedLine (home && head) total,
    taxLine (head && uplift>0) "Add 0.25 percentage points to the base rates for the historical year.",
    baseLine (move && head) ((individualStateBase x).getD 0),
    signedLine (move && head) total,
    signedLine (ok && x.taxpayerIsEstateTrustOrCommonFund) total,
    taxLine true "Treat the levy as regular income tax.",
    baseLine minor.isSome (minor.getD 0) ++
      baseLine parent.isSome ((parent.map Taxable.ParentAmounts.incomeToParent).getD 0),
    installmentLine parent.isSome ((parent.map Taxable.ParentAmounts.extraTaxCents).getD 0),
    taxLine hasIndex "FTB annually recomputes the specified brackets.",
    quarterDate hasIndex ⟨x.yearForIndex,8,1⟩,
    taxLine hasIndex "Obtain the all-items June-to-June California CPI change from DIR." ++
      missingEstimate (hasIndex && !update) "Compare the entered CPI change with the published adjustment.",
    [clause update False (.count (10000+x.changeJuneToJuneBps).toNat)],
    baseLine update (Definitions.indexCA x.priorBracketDollars x.changeJuneToJuneBps),
    signedLine move (Taxable.columnsCA inc).2.1,
    signedLine move inc.currentResidentInterval,
    signedLine move inc.currentSourcedNonresidentInterval,
    baseLine move (Taxable.columnsCA inc).2.2,
    baseLine move inc.residentIntervalNOL,
    baseLine move inc.nonresidentSourceNOL,
    signedLine move inc.sourcedDeferredAndSuspendedNonresidentHistory]⟩

def statePartYear : StateRateProof :=
  ⟨.hoh,false,200000,some ⟨200000,82000,18500,-500,7000,2500⟩,none,none,2025,21527,300⟩

def regularTable (ca : Bool) (q : TableReading.Facts) : EstimateLine :=
  let use := TableReading.listed ca q
  let b := TableUse.excepted ca q.context
  [clause use (b || q.furtherWorksheet) (.signedDollars (TableReading.tax ca q))] ++
    missingEstimate (use && !b && q.furtherWorksheet) "Compute the special worksheet before assigning any table tax."

theorem assessed_table_cell (ca : Bool) (x : TableReading.Facts) (d : Int) :
    ((regularTable ca x).map judge).head? = some (.enacted (.signedDollars d)) ↔
      Assess.tableOrder ca x = .assigned (TableReading.charge ca) (some d) := by
  simp only [regularTable, List.map_append, List.map_cons, List.map_nil, List.cons_append, List.head?_cons]
  unfold judge clause Assess.tableOrder TableReading.outcome
  cases TableReading.listed ca x <;> cases TableUse.excepted ca x.context <;>
    cases x.furtherWorksheet <;> simp

def federalTablePlan (x : TableReading.Facts) : Plan Effect :=
  let window := TableReading.listed false x
  let b := TableUse.excepted false x.context
  let appl := window && !b
  ⟨"US:3",[
    taxUnless window b "Substitute the table for §1, subject to applicable worksheets.",
    taxLine (appl && !x.itemizes) "Standard deduction.",
    signedLine window x.taxable,
    regularTable false x,
    baseLine true 99999,
    taxLine (appl && x.itemizes) "2025 tables extend to itemizers.",
    taxLine b "Section 3 does not apply.",
    taxLine (x.context.kind == .periodChange) "Short accounting-period change.",
    taxLine (x.context.kind == .estate || x.context.kind == .trust) "Fiduciary outside the individual table.",
    taxLine appl "Treat table tax as imposed under §1.",
    taxLine appl "Compute taxable income under §63.",
    taxLine true "See §6014 for computation by the Secretary."]⟩

def stateTablePlan (x : TableReading.Facts) : Plan Effect :=
  ⟨"17048",[
    regularTable true x ++ taxUnless (TableReading.listed true x) (TableUse.excepted true x.context)
      "Treat as §17041 tax under the annual filing-category table.",
    taxLine (TableUse.excepted true x.context) "Use the alternative computation.",
    taxLine x.context.specialDistribution "Lump-sum distribution taxed under §17504(b).",
    taxLine (x.context.kind == .periodChange) "Short accounting-period change.",
    taxLine (x.context.kind == .estate || x.context.kind == .trust) "Fiduciaries use schedules."]⟩

def stateHealthPlan (q : Imposition.StateTax) : Plan Effect :=
  let t := Imposition.stateTax q
  let on := t.isSome
  ⟨"17043",[
    installmentLine on ((t.map Imposition.StateEffect.surchargeCents).getD 0) ++
      signedLine on ((t.map Imposition.StateEffect.dollarsOn540).getD 0),
    taxLine (on && q.administeringUnderPart10point2) "Administer as §17041 tax under Part 10.2.",
    taxLine on "Apply the exclusions only to the additional 1% tax.",
    taxLine (on && q.asserted.contains .credits17039) "Disallow §17039 credits against this levy.",
    taxLine (on && q.asserted.contains .filingOrIndex17041) "Disallow §17041 threshold changes.",
    taxLine (on && q.asserted.contains .joint17045) "Do not double the threshold for joint filers."]⟩

def jointRatePlan (q : Assess.JointAmount) : Plan Effect :=
  let t := Assess.jointTaxes q
  let mills := ((t.map Assess.JointTaxes.doubleTaxOnHalfInMills).getD 0).toNat
  ⟨"17045",[
    [clause t.isSome False (.fractionalDollars mills 1000)] ++
      signedLine t.isSome ((t.map Assess.JointTaxes.on2025FormInDollars).getD 0),
    taxLine (q.eligibleJoint18521OrSurvivor17046 == .qss) "Use the joint computation for the surviving spouse."]⟩

def localLevyPlan (x : Assess.LocalCharge) : Plan Effect :=
  let license := x.onBusinessLicense && x.measuredByGrossReceipts && x.otherwiseAuthorized
  let levy := x.issuer != .other && x.causingLevyOrCollectionOnAnyIncome
  ⟨"17041.5",[
    taxUnless levy license "Local income levy or collection prohibited regardless of residence or charter.",
    taxLine (levy && license) "Otherwise authorized business license measured by gross receipts permitted."]⟩
end TaxLaw.IncomeDeductionsLaw
