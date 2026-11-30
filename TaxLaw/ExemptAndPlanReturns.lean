import TaxLaw.MarketEntries

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive Failure6652 where
  | dividend | patronage | tips | exemptReturn | exemptNoticeI | annualOpen | applicationMaterials | trustTermination | splitTrust | listedShelter | socialNotice | planRegister | planChange | planStatements | usProperty | pensionWithholding | rollover | bondCert | startup | controlChange | employment | reimbursement | stockDeferral
  deriving Repr, DecidableEq, ToJson, FromJson

structure FailureOfNotice where
  kind : Failure6652
  dueYear : Nat
  failures : Nat := 1
  taxOnMissingTipsCents : Nat := 0
  lateDays : Nat := 0
  afterDemandDays : Nat := 0
  -- Receipts, trust gross income or §6039C sum of FMVs as appropriate.
  gross : Nat := 0
  negligentOrIntentional : Bool := false
  knowing : Bool := false
  yearsCovered : Nat := 1
  reasonableCause : Bool := false
  covered6724 : Bool := false
  deriving Repr, ToJson, FromJson
structure Indexed6652 where
  organizationTrigger : Nat
  trustTrigger : Nat
  ordinaryMax : Nat
  managerMax : Nat
  highDay : Nat
  highMax : Nat

/-- Rev. Procs. 2023-34 §3.54 and 2024-40 §2.54. -/
def amounts6652 (due : Nat) : Indexed6652 :=
  if due == 2025 then ⟨1274000,318500,12500,6000,125,63500⟩
  else ⟨1309500,327000,13000,6500,130,65000⟩
structure Charge6652 where
  primaryCents : Nat
  demandDollars : Nat
  duplicateLiabilityCents : Nat
  c1or2or3 : Bool
  deriving Repr, DecidableEq, ToJson
def returnFailureCharge (x : FailureOfNotice) : Charge6652 :=
  let p := amounts6652 x.dueYear
  let n := x.failures
  let day := x.lateDays
  let k := x.kind
  let indexed := [Failure6652.exemptReturn,.annualOpen,.applicationMaterials,.trustTermination,
    .splitTrust,.listedShelter].contains k
  let low := min p.ordinaryMax (25*day)
  let high := min p.highMax (p.highDay*day)
  let reports := (if x.negligentOrIntentional then 100 else 50)*n
  -- §6652(n) sets fixed amounts without this section's cause exception.
  let relieved := (x.reasonableCause && k != .employment) || (x.covered6724 && k == .planStatements)
  let dollars := match k with
    | .dividend | .patronage => min 1000 n
    | .exemptReturn | .annualOpen => if k == .exemptReturn && x.gross > p.organizationTrigger then high else low
    | .applicationMaterials => 25*day
    | .trustTermination => min p.managerMax (10*day)
    | .splitTrust => if x.gross > p.trustTrigger then high else low
    | .listedShelter => high
    | .socialNotice => min 5000 (20*day)
    | .planRegister => min 50000 (10*n*day)
    | .planChange => min 10000 (10*day)
    | .planStatements => min 150000 (250*day)
    | .usProperty => min 25000 (25*day)
    | .pensionWithholding | .rollover | .stockDeferral => min 50000 (100*n)
    | .bondCert => 100*n
    | .startup => reports*max 1 x.yearsCovered
    | .controlChange => min 100000 (500*day)
    | .employment => reports
    | .reimbursement => min 2500 (50*n)
    | .tips | .exemptNoticeI => 0
  let primary := if relieved then 0 else
    if k == .tips then (x.taxOnMissingTipsCents+1)/2 else
    if k == .usProperty || (k == .exemptReturn && x.gross ≤ p.organizationTrigger)
    then min (100*dollars) (5*x.gross) else 100*dollars
  let demand := if relieved then 0 else
    match k with
    | .splitTrust | .trustTermination | .exemptReturn => min p.managerMax (10*x.afterDemandDays)
    | .listedShelter => min p.ordinaryMax (p.highDay*x.afterDemandDays)
    | .socialNotice => min 5000 (20*x.afterDemandDays)
    | _ => 0
  ⟨primary,demand,if k == .splitTrust && x.knowing then primary else 0,indexed⟩
def priceReturnFailure (x : FailureOfNotice) : Option Charge6652 := do
  guard (x.dueYear == 2025 || x.dueYear == 2026)
  return returnFailureCharge x
def splitTrustReturn : FailureOfNotice :=
  {kind := .splitTrust, dueYear := 2026, gross := 327001, lateDays := 2, knowing := true}
theorem strict_trust_receipts_threshold :
    (returnFailureCharge splitTrustReturn).duplicateLiabilityCents = 26000 ∧
    (returnFailureCharge {splitTrustReturn with gross := 327000}).duplicateLiabilityCents = 5000 ∧
    (returnFailureCharge {splitTrustReturn with kind := .exemptReturn, gross := 101}).primaryCents = 505 :=
  by decide +kernel

def unfiledDeclarationsRows (x : FailureOfNotice) : TradeRows :=
  let v := returnFailureCharge x
  let k := x.kind
  let p := amounts6652 x.dueYear
  let amount (b : Bool) := ratioIf b v.primaryCents 100
  let pay (t : Failure6652) := amount (t == k)
  let collect (b : Bool) := valueIf b v.demandDollars

  List.flatten
    [[[amount (.dividend == k || k == .patronage)],
      [pay .dividend],
      [pay .patronage],
      [amount (.dividend == k || k == .patronage)],
      [pay .tips]],
     List.replicate 4 [pay .exemptReturn],
     [[collect (k == .exemptReturn || k == .splitTrust)],
      [collect (k == .exemptReturn || k == .splitTrust)],
      [pay .annualOpen],
      [pay .applicationMaterials],
      [traceIf (k == .exemptNoticeI) "Exempt §6033(i)"],
      [pay .trustTermination],
      [collect (k == .trustTermination)],
      [pay .splitTrust],
      [pay .splitTrust],
      [amount (k == .splitTrust && x.gross > p.trustTrigger)],
      [pay .splitTrust],
      [ratioIf (k == .splitTrust && x.knowing) v.duplicateLiabilityCents 100],
      [pay .listedShelter],
      [collect (k == .listedShelter)],
      [collect (k == .listedShelter)],
      [checkIf (k == .listedShelter) "§4965 definitions including entity manager"],
      [pay .socialNotice],
      [collect (k == .socialNotice)],
      [traceIf x.reasonableCause "Reasonable cause"]],
     List.replicate 3 [traceIf (v.c1or2or3 || k == .socialNotice) "Demand. Duty-holder classification. Joint and several on same failure."],
     List.replicate 4 [amount v.c1or2or3],
     [[pay .planRegister],
      [pay .planChange],
      [pay .planStatements]],
     List.replicate 4 [pay .usProperty],
     [[ratioIf (k == .usProperty) x.gross 20],
      [ratioIf (k == .usProperty) x.gross 20],
      [traceIf false ""],
      [pay .pensionWithholding],
      [pay .rollover],
      [pay .bondCert],
      [pay .startup],
      [pay .controlChange],
      [checkIf true "Subtitle E"],
      [pay .employment],
      [pay .reimbursement],
      [pay .stockDeferral]]]

def missingNoticesCalcRule (k : String) (x : FailureOfNotice) : Option (Resolution Charge6652) := do
  guard (["US:6652"].contains k)
  let r ← priceReturnFailure x
  return .onlyWhen true r r

theorem missingNoticesCalc_exact (k : String) (x : FailureOfNotice) (r : Charge6652) :
    resolve (missingNoticesCalcRule k) x = some r ↔ permits (missingNoticesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive MissingNoticesQuestion where
  | unfiledDeclarations (facts : FailureOfNotice)
  deriving Repr, ToJson, FromJson

def missingNoticesPlan : MissingNoticesQuestion → Plan TradeEffect
  | .unfiledDeclarations x => ⟨"US:6652",unfiledDeclarationsRows x⟩

abbrev missingNoticesRule := readPlan missingNoticesPlan
theorem missingNotices_cases (k : String) (x : MissingNoticesQuestion) (v : Judgments TradeEffect) :
    resolve (missingNoticesRule k) x = some v ↔ permits (missingNoticesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
