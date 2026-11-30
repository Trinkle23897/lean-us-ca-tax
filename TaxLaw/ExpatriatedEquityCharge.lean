import TaxLaw.MarketEntries
import TaxLaw.Redetermination

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
inductive ValuationEvent where
  | heldOnMove | cancelled (d : Date) | laterGrant (d : Date) (nonlapseRestrictionCancelled : Bool)
  deriving Repr, ToJson, FromJson
inductive InvertedAward where
  | option | appreciationRight | other | statutoryOption | qualifiedPlan
  deriving Repr, BEq, ToJson, FromJson
structure InversionEquity where
  moved : Date
  insiderOn : Date
  stockLinkServiceAndIndividualOrFamily : Bool
  shareholderRecognizesGain : Bool
  event : ValuationEvent
  award : InvertedAward
  valueAtStatutoryDate : Nat
  section16IfPublicOnly : Bool := false
  expandedGroupMemberMinControlBP : Option Nat := none
  exemptRealizationDate : Option Date := none
  companyTaxPaid : Nat := 0
  deriving Repr, ToJson, FromJson

def inversionBeginning (x : InversionEquity) := Procedure.months {x.moved with year := x.moved.year-1} 6
def insideInversion (x : InversionEquity) (d : Date) :=
  (inversionBeginning x).stamp ≤ d.stamp && d.stamp < (Procedure.months (inversionBeginning x) 12).stamp
def belongsToGroup (x : InversionEquity) := x.expandedGroupMemberMinControlBP.all (fun p => p > 5000 && p ≤ 10000)

def beforeCancellation (d : Date) :=
  if d.day > 1 then {d with day := d.day-1}
  else Procedure.monthEndAfter {d with year := d.year-1} 11
def stockDate4985 (x : InversionEquity) : Option Date :=
  match x.event with
  | .heldOnMove => some x.moved
  | .cancelled d =>
    if d.valid && insideInversion x d && d.stamp < x.moved.stamp then some (beforeCancellation d) else none
  | .laterGrant d _ =>
    if d.valid && insideInversion x d && x.moved.stamp < d.stamp then some d else none

def exercisedInTime (x : InversionEquity) :=
  x.exemptRealizationDate.any (fun d => insideInversion x d && d.stamp ≤ x.moved.stamp)
def liableInsider (x : InversionEquity) :=
  insideInversion x x.insiderOn && belongsToGroup x && x.shareholderRecognizesGain
def taxableAward (x : InversionEquity) :=
  liableInsider x && (stockDate4985 x).isSome && x.stockLinkServiceAndIndividualOrFamily &&
    !(x.award == .statutoryOption || x.award == .qualifiedPlan || exercisedInTime x)
def insiderChargeCents (x : InversionEquity) :=
  20*((if taxableAward x then x.valueAtStatutoryDate else 0)+
    (if liableInsider x then x.companyTaxPaid else 0))
def insiderBill (x : InversionEquity) : Option Nat := do
  guard (x.moved.valid2025 && x.insiderOn.valid && x.exemptRealizationDate.all Date.valid)
  return insiderChargeCents x

def inversionEquityRows (x : InversionEquity) : TradeRows :=
  let q := liableInsider x
  let b := taxableAward x
  let d := stockDate4985 x
  let mode := match x.event with | .heldOnMove => 8 | .cancelled .. => 9 | .laterGrant .. => 10
  let date (n : Nat) := dateIf (b && mode == n) (d.getD x.moved)
  let value := valueIf b x.valueAtStatutoryDate
  let paid := q && x.companyTaxPaid > 0

  [[ratioIf (insiderBill x).isSome (insiderChargeCents x) 100],
   [ratioIf q 20 100]] ++
  List.replicate 3 [value] ++
  [[valueIf (b && (x.award == .option || x.award == .appreciationRight)) x.valueAtStatutoryDate],
   [valueIf (b && x.award == .other) x.valueAtStatutoryDate],
   [dateIf b (d.getD x.moved)],
   [date 8],
   [date 9],
   [date 10],
   [traceIf x.shareholderRecognizesGain "Gain gate met"],
   [valueIf (exercisedInTime x) 0],
   [valueIf (exercisedInTime x && x.award == .option) 0],
   [valueIf (exercisedInTime x && x.award != .option) 0],
   [dateIf q (inversionBeginning x)],
   [dateIf q (inversionBeginning x)],
   [dateIf (q && !x.section16IfPublicOnly) x.insiderOn],
   [dateIf (q && x.section16IfPublicOnly) x.insiderOn],
   [dateIf true x.moved],
   [dateIf true x.moved],
   [value],
   [valueIf (x.award == .statutoryOption || x.award == .qualifiedPlan) 0],
   [valueIf (x.award == .statutoryOption) 0],
   [valueIf (x.award == .qualifiedPlan) 0],
   [traceIf (belongsToGroup x) "Expanded group"],
   [value],
   [traceIf (match x.event with | .laterGrant _ flag => flag | _ => false) "Cancellation of permanent restriction is grant"],
   [valueIf paid x.companyTaxPaid],
   [valueIf paid x.companyTaxPaid],
   [valueIf paid 0],
   [checkIf b "Ignore all but restrictions that will never lapse"],
   [value],
   [traceIf q "Subtitle A treatment for procedure"],
   [checkIf q "Antiavoidance regulations"]]


def newGrant (day : Nat) : InversionEquity :=
  {moved := ⟨2025,5,30⟩,insiderOn := ⟨2025,5,30⟩, stockLinkServiceAndIndividualOrFamily := true,
   shareholderRecognizesGain := true, event := .laterGrant ⟨2025,11,day⟩ false,
   award := .option, valueAtStatutoryDate := 60000}
theorem inversion_window_half_open :
    insiderBill (newGrant 29) = some 1200000 ∧ insiderBill (newGrant 30) = some 0 ∧
    insiderBill {newGrant 29 with companyTaxPaid := 15000} = some 1500000 := by decide +kernel

def expatriatedEquityCalcRule (k : String) (x : InversionEquity) : Option (Resolution Nat) := do
  guard (["US:4985"].contains k)
  let r ← insiderBill x
  return .onlyWhen true r r

theorem expatriatedEquityCalc_exact (k : String) (x : InversionEquity) (r : Nat) :
    resolve (expatriatedEquityCalcRule k) x = some r ↔ permits (expatriatedEquityCalcRule k) x r :=
  prescribed_effect _ _ _

inductive InversionCompensation where
  | inversionEquity (facts : InversionEquity)
  deriving Repr, ToJson, FromJson

def expatriatedEquityPlan : InversionCompensation → Plan TradeEffect
  | .inversionEquity x => ⟨"US:4985",inversionEquityRows x⟩

abbrev expatriatedEquityRule := readPlan expatriatedEquityPlan
theorem expatriatedEquity_cases (k : String) (x : InversionCompensation) (v : Judgments TradeEffect) :
    resolve (expatriatedEquityRule k) x = some v ↔ permits (expatriatedEquityRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
