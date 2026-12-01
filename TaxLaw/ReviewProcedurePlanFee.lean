import TaxLaw.ReviewProcedureCommon
import TaxLaw.ResearchFee

namespace TaxLaw.ReviewProcedure
open Lean
open California (Date)

-- IRS PCORI Q&A 3 and Notice 2026-69. Federal fiscal years
-- 2013 through 2027 inclusive. Ending date controls the fee.
def pcoriCents (day : Date) : Option Nat := do
  guard (day.valid && 20121001 ≤ day.stamp && day.stamp ≤ 20290930)
  let fy := day.year + (if day.month ≥ 10 then 1 else 0)
  [100,200,208,217,226,239,245,254,266,279,300,322,347,384,405][fy-2013]?

inductive HealthArrangement where
  | policy
  | careAgreement (fixedPaymentOrPremiumReceived providesOrArrangesCare : Bool)
  | selfFunded (sponsor : Insurers.Covering) (partNotThroughPolicy : Bool)
  deriving Repr, ToJson, FromJson

structure CoveredLives where
  kind : HealthArrangement
  usResidentAccidentOrHealthCoverage : Bool
  substantiallyAllExcepted : Bool
  program : Insurers.Program
  begins : Date
  ends : Date
  -- Consecutive runs of (days, daily covered lives) under actual count.
  -- Exclude lives in exempt governmental programs.
  dailyCounts : List (Nat × Nat)
  deriving Repr, ToJson, FromJson

def payerRole : HealthArrangement → Option Insurers.Covering
  | .policy | .careAgreement true true => some .policyOrFixedPaymentProvider
  | .selfFunded sponsor true => if sponsor == .policyOrFixedPaymentProvider then none else some sponsor
  | _ => none

def actualPCORI (policy : Bool) (x : CoveredLives) : Option Insurers.ResearchBill := do
  guard (x.begins.valid && x.ends.valid && x.begins.stamp ≤ x.ends.stamp)
  let zero : Insurers.ResearchBill := ⟨none,0,none,0⟩
  let some role := payerRole x.kind | return zero
  let days := Home.ordinal x.ends + 1 - Home.ordinal x.begins
  let lives := (x.dailyCounts.map (fun (n,v) => n*v)).sum
  let q : Insurers.PlanFee := ⟨role,x.usResidentAccidentOrHealthCoverage,x.substantiallyAllExcepted,
    !policy,x.program,x.ends,lives,days,true⟩
  if Insurers.issued q != policy || !Insurers.healthFee q then return zero
  guard (days > 0 && x.dailyCounts.all (fun p => p.1 > 0) && (x.dailyCounts.map Prod.fst).sum == days)
  let rate ← pcoriCents x.ends
  return ⟨some (Insurers.payerPCOR role),rate,some ⟨x.ends.year+1,7,31⟩,(rate*lives+days/2)/days⟩

def pcoriEvidence (policy : Bool) (x : CoveredLives) : Findings :=
  match actualPCORI policy x with
  | none => [showIf true (.missing "Year-end PCORI rate and complete daily count under the actual count method.")]
  | some r =>
    [showIf true (.finding "Subject to the selected PCORI fee" r.payer.isSome),
     showIf r.payer.isSome (.reference (r.payer.getD "")),
     showIf r.payer.isSome (.units "adjusted per-life charge, cents" r.ratePerLifeCents),
     showIf true (.cents r.feeCents),
     showIf r.payer.isSome (.duty "File second-quarter Form 720 by July 31 of the following year, subject to weekend and legal holiday rules."),
     showIf r.payer.isSome (.date (r.dueNominal.getD x.ends))]

def feeCase (policy : Bool) : CoveredLives :=
  if policy then
    ⟨.careAgreement true true,true,false,.otherPublic,⟨2024,10,1⟩,⟨2025,9,30⟩,[(365,1000)]⟩
  else
    ⟨.selfFunded .employer true,true,false,.otherPublic,⟨2024,10,2⟩,⟨2025,10,1⟩,[(365,1000)]⟩

def pcoriRule (policy : Bool) := ReviewEvidence.rule (pcoriEvidence policy) (feeCase policy)

theorem fiscal_boundaries_and_arrangements :
    (actualPCORI true (feeCase true)).map (·.feeCents) = some 347000 ∧
    (actualPCORI false (feeCase false)).map (·.feeCents) = some 384000 ∧
    (actualPCORI true {feeCase true with kind := .careAgreement false true}).map (·.feeCents) = some 0 ∧
    actualPCORI false {feeCase false with dailyCounts := [(364,1000)]} = none ∧
    pcoriCents ⟨2026,10,1⟩ = some 405 ∧ pcoriCents ⟨2027,10,1⟩ = none := by decide +kernel
end TaxLaw.ReviewProcedure
