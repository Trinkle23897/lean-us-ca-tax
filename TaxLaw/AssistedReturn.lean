import TaxLaw.BenefitTransfer
namespace TaxLaw.Norms
open Lean
open PersonalCredit
structure Assisted where
  employerMAGI : Nat
  medicareWages : Nat
  usExcluded : Nat
  caExcluded : Nat
  creditCostsBeforeLimit : Nat
  form1040Line1f : Int
  application : Application
  deriving Repr,ToJson
def wellFunded (x : Placement) :=
  x.verifiedSingleChildStatusCostsPlanPayrollAndNoOtherIssues &&
    x.ordinaryWages ≥ 90000 && funded x ≤ x.costsByLicensedAgency &&
    x.stockBP ≤ 10000 && x.voteBP ≤ 10000 &&
    (eligible137 x || x.currentT+x.taxedForeignBenefitsInPriorYears == 0) &&
    x.previouslyUsedCreditCosts ≤ 17280 && x.previouslyUsed137 ≤ 17280 &&
    (if x.domesticAtStart then x.taxedForeignBenefitsInPriorYears == 0
     else !x.publicCustodyInCalifornia && x.previouslyUsed137 == 0 && x.previouslyUsedCreditCosts == 0)
def assistedReturn (x : Placement) : Except String Assisted := do
  if !wellFunded x then
    throw "Verify one final adoption, minor, HOH, ordinary W-2 box 1/3/5 and code T, program tests and funding"
  let b := worksheet137 x
  let u := exclusion137 b
  let some s := localBenefits b x.stateTribalConformity
    | throw "Confirm whether California's specified §137 incorporates this tribal determination."
  let r ← applyAdoption (updatedAdoption x u s)
  let wages := x.ordinaryWages+x.currentT
  if r.owner.federal.line.agi+u ≠ wages || r.owner.california.worldAGI+s ≠ wages then
    throw "Modified income, adoption assistance and ordinary wage reconciliation failed"
  return ⟨b.magi137,wages,u,s,x.costsByLicensedAgency-funded x,(x.currentT:Int)-u,r⟩

theorem two_modified_incomes (x : Placement) (a : Assisted) (ok : assistedReturn x = .ok a) :
    a.employerMAGI = a.medicareWages+x.taxedForeignBenefitsInPriorYears ∧
    a.application.owner.federal.line.agi + a.usExcluded = a.medicareWages ∧
    a.application.owner.california.worldAGI + a.caExcluded = a.medicareWages ∧
    a.form1040Line1f + a.usExcluded = x.currentT := by
  simp only [assistedReturn] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Bind.bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rw [←Except.ok.inj ok];dsimp [worksheet137] at *;grind

def employerExample (wage : Nat) : Placement :=
  ⟨wage,true,⟨.noFinding,false,false,true⟩,true,20000,0,8000,0,0,0,
    .civilian ⟨true,true,5000,100000,true,true⟩ true,false,0,0,none,true⟩
def deemedExample (hasPlan : Bool) : Placement :=
  let a := employerExample 95000
  {a with
    currentT := 0,costsByLicensedAgency := 2200,found := ⟨.state,true,true,true⟩,
    employerProgram := if hasPlan then a.employerProgram else .none}
def laterFinal := {employerExample 180000 with
   costsByLicensedAgency := 36000,domesticAtStart := false,publicCustodyInCalifornia := false,
   taxedForeignBenefitsInPriorYears := 9280}
end TaxLaw.Norms
