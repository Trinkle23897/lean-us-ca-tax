import TaxLaw.MarketEntries
import TaxLaw.TaxAdministration

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive IslandStatus where
  | mainland | puertoRico | samoa | mirror
  deriving Repr, DecidableEq, ToJson, FromJson

inductive AdvanceChange where
  | none | filed | child | marriage | income | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure CreditsPossession where
  place : IslandStatus
  month : California.Date
  -- Annual costs exclude administration.
  forgoneRevenue : Nat := 0
  paidRefunds : Nat := 0
  approvedWorkforceCredit : Bool := false
  outreach : Nat := 0
  costPuerto2019 : Nat := 0
  cumulativeIndexBP : Nat := 0
  dataProvided : Bool := false
  -- IRS §24(i)(1) estimate under reference-year rules, including updates,
  -- ages in the payment year and exclusion of deaths known at year start.
  estimatedRefundableCents : Nat := 0
  mainlandTest : Bool := false
  mostRecentReturnUnavailable : Bool := false
  advanceChange : AdvanceChange := .none
  optedOut : Bool := false
  approvedAdvanceProgram : Bool := false
  mirrorOptedIn : Bool := false
  paidAdvanceToDate : Nat := 0
  deriving Repr, ToJson, FromJson
def islandIndex (x : CreditsPossession) (base unitDollars : Nat) :=
  let units := unitDollars*10000
  let index := if x.month.year > 2021 then x.cumulativeIndexBP else 0
  (base*(10000+index)+units/2)/units*unitDollars
def islandBase (x : CreditsPossession) :=
  let base := max 200 ((x.costPuerto2019+500000)/1000000)
  if x.place == .puertoRico then islandIndex x (base*1000000) 1000000
  else if x.place == .samoa then islandIndex x 16000000 100000 else 0
def annualIslandMatch (x : CreditsPossession) :=
  let base := islandBase x
  let cost := x.forgoneRevenue+x.paidRefunds
  match x.place with
  | .puertoRico => min (cost-base) (3*base)
  | .samoa => min cost base
  | .mirror => cost
  | .mainland => 0
structure IslandBudget where
  indexedBase : Nat
  annualReimbursement : Nat
  outreachLimit : Nat
  amountAfterReporting : Nat
  advanceReferenceYear : Option Nat
  aggregateAdvanceCents : Nat
  remainingCents : Nat
  equalMonthlyCents : Nat
  statementBy : Option California.Date
  possessionSupplement2021 : Nat
  deriving Repr, DecidableEq, ToJson
def creditsInPossession (x : CreditsPossession) : IslandBudget :=
  let t := x.month
  let q := x.place
  let eligible := t.valid && t.year ≥ 2021 && q != .mainland && (q == .mirror || x.approvedWorkforceCredit)
  let pay := if eligible then annualIslandMatch x else 0
  let educate := if eligible && t.year ≤ 2025 then min x.outreach (if q == .puertoRico then 1000000 else 50000) else 0
  let program := x.approvedAdvanceProgram && (q == .samoa || (q == .mirror && x.mirrorOptedIn))
  let advance := Examination.advancePeriod t && !x.optedOut && (x.mainlandTest || program)
  let annual := if advance then x.estimatedRefundableCents/2 else 0
  let left := annual-x.paidAdvanceToDate
  let statement := t.year == 2021 && (x.paidAdvanceToDate > 0 || annual > 0)
  ⟨islandBase x,pay,educate,if x.dataProvided then pay+educate else 0,
   if !advance then none else some (if x.mostRecentReturnUnavailable then 2019 else 2020),
   annual,left,if advance then left/(13-t.month) else 0,if statement then some ⟨2022,1,31⟩ else none,
   if program && t.year == 2021 then 300000 else 0⟩
def possessionBudget (x : CreditsPossession) : Option IslandBudget :=
  if x.month.valid then some (creditsInPossession x) else none
def mainlandSummer : CreditsPossession :=
  {place := .mainland,month := ⟨2021,7,1⟩,mainlandTest := true,estimatedRefundableCents := 360000}
def puertoReimbursement : CreditsPossession :=
  {place := .puertoRico,month := ⟨2025,12,1⟩,approvedWorkforceCredit := true,paidRefunds := 980000000,
   outreach := 1300000, cumulativeIndexBP := 2000,dataProvided := true}
theorem advance_period_closed :
    (creditsInPossession mainlandSummer).equalMonthlyCents = 30000 ∧
    (creditsInPossession {mainlandSummer with month := ⟨2025,7,1⟩}).aggregateAdvanceCents = 0 :=
  by decide +kernel
theorem outreach_sunset :
    (creditsInPossession puertoReimbursement).amountAfterReporting = 721000000 ∧
    (creditsInPossession {puertoReimbursement with month := ⟨2026,1,1⟩}).outreachLimit = 0 :=
  by decide +kernel

def islandEarnedCreditRows (x : CreditsPossession) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let z := creditsInPossession x
  let base := z.indexedBase
  let cost := x.forgoneRevenue+x.paidRefunds
  let indexed := x.month.year > 2021
  let outreach := x.month.year ≥ 2021 && x.month.year ≤ 2025
  let pr := x.place == .puertoRico
  let mirror := x.place == .mirror
  let sam := x.place == .samoa

  List.flatten
    [[[val pr z.amountAfterReporting],
      [val pr z.annualReimbursement],
      [val pr z.outreachLimit],
      [val (pr && outreach) x.outreach],
      [val (pr && outreach) 1000000],
      [ok (pr && x.approvedWorkforceCredit)],
      [val pr z.annualReimbursement],
      [val pr z.annualReimbursement],
      [val pr (cost-base)],
      [val pr cost],
      [val pr base],
      [val pr (3*base)],
      [val pr (max 200000000 ((x.costPuerto2019+500000)/1000000*1000000))],
      [val pr x.costPuerto2019],
      [val pr 200000000],
      [val (pr && indexed) base],
      [val (pr && indexed) base],
      [countIf (pr && indexed) x.cumulativeIndexBP],
      [val pr 1000000]],
     List.replicate 4 [ok x.dataProvided],
     [[val pr cost],
      [val mirror z.amountAfterReporting],
      [val mirror cost],
      [val mirror z.outreachLimit],
      [val (mirror && outreach) x.outreach],
      [val (mirror && outreach) 50000],
      [ok (mirror && x.dataProvided)],
      [val sam z.amountAfterReporting],
      [val sam z.annualReimbursement],
      [val sam cost],
      [val sam base],
      [val sam z.outreachLimit],
      [val (sam && outreach) x.outreach],
      [val (sam && outreach) 50000],
      [ok (sam && x.approvedWorkforceCredit)],
      [val (sam && indexed) base],
      [val (sam && indexed) base],
      [countIf (sam && indexed) x.cumulativeIndexBP],
      [val (sam && indexed) 100000],
      [ok (sam && x.dataProvided)],
      [checkIf x.dataProvided "31 USC §1324"]]]

def advance2021Rows (x : CreditsPossession) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let z := creditsInPossession x
  let active := Examination.advancePeriod x.month
  let change := x.advanceChange
  let mirror := x.place == .mirror
  let sam := x.place == .samoa

  List.flatten
    [[[pay active z.equalMonthlyCents],
      [pay active z.aggregateAdvanceCents],
      [pay active z.aggregateAdvanceCents]],
     List.replicate 3 [num z.advanceReferenceYear],
     [[countIf active x.month.year],
      [num z.advanceReferenceYear],
      [ok (active && change != .none)],
      [ok (active && change == .filed)],
      [ok (active && change != .filed && change != .none)],
      [pay active z.remainingCents],
      [checkIf active "Available information for §24(i)(1) status"],
      [checkIf active "Omit deaths known at year's start"],
      [traceIf active "Online elections and updates"],
      [ok x.optedOut],
      [ok (change != .none)],
      [ok (change == .child)],
      [ok (change == .marriage)],
      [ok (change == .income)],
      [ok (change == .other)],
      [day z.statementBy],
      [traceIf active "Electronic funds transfer"],
      [checkIf active "§6428A(f)(3)(B) and (C)"]],
     List.replicate 3 [traceIf active "Specified offsets prohibited"],
     List.replicate 3 [ok x.mainlandTest],
     [[ok (mirror && x.mirrorOptedIn)],
      [val mirror z.possessionSupplement2021],
      [val sam z.possessionSupplement2021],
      [traceIf (z.possessionSupplement2021 > 0) "May pay on request and approval"],
      [ok (!active)],
      [ok (x.month.stamp < 20210701)],
      [ok (x.month.stamp > 20211231)],
      [checkIf active "Implementing guidance"]]]

def territorialCreditsCalcRule (k : String) (x : CreditsPossession) : Option (Resolution IslandBudget) := do
  guard (["US:7530","US:7527A"].contains k)
  let r ← possessionBudget x
  return .onlyWhen true r r

theorem territorialCreditsCalc_exact (k : String) (x : CreditsPossession) (r : IslandBudget) :
    resolve (territorialCreditsCalcRule k) x = some r ↔ permits (territorialCreditsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive TerritorialCreditsQuestion where
  | islandEarnedCredit (facts : CreditsPossession)
  | advance2021 (facts : CreditsPossession)
  deriving Repr, ToJson, FromJson

def territorialCreditsPlan : TerritorialCreditsQuestion → Plan TradeEffect
  | .islandEarnedCredit x => ⟨"US:7530",islandEarnedCreditRows x⟩
  | .advance2021 x => ⟨"US:7527A",advance2021Rows x⟩

abbrev territorialCreditsRule := readPlan territorialCreditsPlan
theorem territorialCredits_cases (k : String) (x : TerritorialCreditsQuestion) (v : Judgments TradeEffect) :
    resolve (territorialCreditsRule k) x = some v ↔ permits (territorialCreditsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
