import TaxLaw.ReciprocalCredit
namespace TaxLaw.ReleaseRefund
open SourceReading Procedure Merchants Lean
structure SettlementFacts where
  taxpayer : Personal.Input
  usIncomeWithholdingAndEstimates : Nat
  old : Owing
  bothClaimsTimelyCAFirstAppliedThenNotifiedIRSValidElectionsNoFeesInterestOrOtherOffsets : Bool
  deriving Repr,ToJson,FromJson
structure CrossPayments where
  usNetTax : Int
  caNetTax : Int
  usExcess : Nat
  caExcess : Nat
  earliestUnder6402m : Option Date
  meetsCAOffsetRequirements : Bool
  afterClaimsClose : Split
  combinedCash : Nat
  deriving DecidableEq,Repr,ToJson
def creditElect (caPaid : Nat) (q : SettlementFacts) (t : Personal.Output) : CrossPayments :=
  let f := t.federal.line
  let u := (Int.ofNat q.usIncomeWithholdingAndEstimates - f.netTax).toNat
  let c := (Int.ofNat caPaid - t.california.netTax).toNat
  let paid := stateFirst u c q.old
  let delayed := f.actc > 0 || f.eitc > 0
  ⟨f.netTax,t.california.netTax,u,c,if delayed then some ⟨2026,2,15⟩ else none,
      qualifies q.old.certificationOfRemainder,paid,paid.usCash+paid.stateCash⟩
def settle (q : SettlementFacts) : Except String CrossPayments := do
  if !q.bothClaimsTimelyCAFirstAppliedThenNotifiedIRSValidElectionsNoFeesInterestOrOtherOffsets ||
    q.taxpayer.base.household.filing != .single then
    throw "Verify credit sequence, timely claims, SALT basis, certified remaining debt and no protected share."
  let t ← Personal.calculate q.taxpayer
  let some ledger := q.taxpayer.localTaxes? | throw "Californian tax payment ledger required."
  let caPaid := ledger.caWithholding + ((SALT.estimates ledger).map (·.amount)).sum
  let s := creditElect caPaid q t
  if s.usExcess>2000000 || q.old.electedNextUS>s.usExcess || q.old.electedNextCA>s.caExcess ||
      s.usNetTax > (q.usIncomeWithholdingAndEstimates:Int) ||
      s.caNetTax > (caPaid:Int) then
     throw "Only ordinary returns without a current balance due, special holds or excess elections."
  return s
theorem taxes_unaffected (caPaid : Nat) (q : SettlementFacts) (t : Personal.Output) (o : Owing) :
    (creditElect caPaid {q with old:=o} t).usNetTax + (creditElect caPaid {q with old:=o} t).caNetTax =
       t.federal.line.netTax + t.california.netTax := rfl
def certified (address : Bool) (n : Nat) (low : Bool) : SettlementFacts :=
  let e : Certified := ⟨.uncollectedAssessment true true,address,true,n,true,true⟩
  let old : Owing := ⟨810,350,120,3400,true,e,300,0⟩
  let w := {Cases.baseline.base.household with wages := if low then 12000 else 100000}
  let paid := SALT.Ledger.mk true (if low then 150 else 6000) [] 0 0 none .income 0 0 none 0
  let person := {Cases.baseline with base := {Cases.baseline.base with household:=w}, localTaxes? := some paid}
  ⟨person,if low then 400 else 18000,old,true⟩
def depositChoices : Article "CA:19303" :=
  ⟨direct (fun individual18501 : Bool => individual18501)
     (fun _ => "Returns must permit multiple direct deposit accounts.")⟩
def trustInstructions : Article "CA:19304" :=
  ⟨onFacts (fun scholarShareAndABLELines : Nat × Nat =>
     scholarShareAndABLELines.1≤5 && scholarShareAndABLELines.2≤5)⟩
def excessCA : Article "CA:19354" :=
  ⟨onFacts (fun x : Nat × Nat × Nat =>
    let (withholding,refundable,against) := x
    withholding+refundable-against)⟩
def noFinalFinding : Article "CA:19355" :=
  ⟨direct (fun coveredRefund : Bool => coveredRefund) (fun _ => "Return correctness undecided.")⟩
def agentsShare : Article "CA:19361" :=
  ⟨onFacts (fun x : Nat × Nat =>
    let (overpaid18662or18666,portionWithheld) := x
    (overpaid18662or18666-portionWithheld,"No interest."))⟩
def carryForward : Article "CA:19362" :=
  ⟨direct (fun overpaidPriorYear : Nat => overpaidPriorYear>0)
    (fun _ => "FTB may provide estimated-tax credit by regulation.")⟩
def estimateRepayment : Article "CA:19363" :=
  ⟨direct (fun estimateOverpaid : Nat => estimateOverpaid>0) (fun _ => "Credit or refund under this article.")⟩
def carriedOver : Article "CA:19364" :=
  ⟨onFacts (fun x : Nat × Nat × Bool =>
      let (year,claimedToNext,_repeatedOnEstimate) := x
      (year+1,claimedToNext,"No original-year credit or refund claim for this amount."))⟩
end TaxLaw.ReleaseRefund
