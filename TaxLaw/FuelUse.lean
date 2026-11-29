import TaxLaw.ArtAndFuel
namespace TaxLaw.JointCondition
open Lean
open California
def exciseTakenBack (x : ManufacturerTax) := 
  Sales.compute ⟨x.useDate,x.taxLocation,.taxableUse,x.facts.affectedExcise,.ordinary,0⟩
def certificate (x : ManufacturerTax) : Except String CertificateResult := do
  let y := x.facts
  if y.wasEligible > y.priorPurchases || y.expectedEligible > y.expectedPurchases ||
     y.affectedExcise > x.amountPaidCents then throw "Review fuel quantities and excise cents"
  let a := mayCertify x
  let v := excludedExcise x
  let wrong := y.gaveCertificate && !a
  if disqualifiedUse x then
    let tax ← exciseTakenBack x
    return ⟨a,wrong,v,some x.reportingPeriodContainingUse,some tax⟩
  else
    return ⟨a,wrong,v,none,none⟩
theorem recapture_on_use (x : ManufacturerTax) (q : CertificateResult) (ok : certificate x = .ok q) :
    (q.periodRecaptured = some x.reportingPeriodContainingUse ↔ disqualifiedUse x) ∧
    (q.useTax.isSome ↔ disqualifiedUse x) ∧
    q.exclusionByValidCertificateCents ≤ x.amountPaidCents := by
  simp only [certificate] at ok
  have cap : excludedExcise x ≤ x.amountPaidCents := by
    unfold excludedExcise; grind
  split at ok <;> try contradiction
  cases d : disqualifiedUse x <;> cases k : exciseTakenBack x <;>
    simp [d,k,Bind.bind,Except.bind,Pure.pure,Except.pure] at ok <;> subst q <;> simp [cap]

def fuelRefund (n : Nat) (spent : Bool) : ManufacturerTax :=
  ⟨⟨true,true,n,100,61,100,true,spent,60000⟩,true,280000,3,.verifiedAllIn 72500,⟨2025,8,4⟩⟩
end TaxLaw.JointCondition
