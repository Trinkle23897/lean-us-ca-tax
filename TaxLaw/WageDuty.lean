import TaxLaw.FilingDuty

namespace TaxLaw.Returns
open Lean TaxCode.Individual

-- Reconcile the inflation-adjusted base plus senior and dependent
-- increments with both charts in the 2025 Form 540 instructions.
-- A qualifying surviving spouse with dependents uses the single row.
def ftbGross := [[22941,38774,50649],[30591,42466,51966],
  [45887,61720,73595],[53537,65412,74912],[61187,73062,82562]]
def ftbAGI := [[18353,34186,46061],[26003,37878,47378],
  [36711,52544,64419],[44361,56236,65736],[52011,63886,73386]]

def chart (amount : Cutoffs → Nat) :=
  [(false,0),(false,1),(true,0),(true,1),(true,2)].map fun (married,n) =>
    [0,1,2].map fun k => amount (limits married n k)

theorem both_ftb_charts : chart Cutoffs.gross = ftbGross ∧ chart Cutoffs.agi = ftbAGI := by decide +kernel

structure Worker where
  ageUnderFilingRules : Nat
  blind : Bool
  wages : Nat
  withheldFederal : Nat
  withheldCA : Nat
  deriving Repr, ToJson, FromJson

structure WagesOnly where
  first : Worker
  jointSpouse : Option Worker
  canClaimFirstAsDependent : Bool
  verifiedFullYearDomesticWagesSSNsAgesAndNoSpecialDuties : Bool
  claimCalEITCIfEligible : Bool
  deriving Repr, ToJson, FromJson

inductive Finding where | required | noIdentifiedDuty | review
  deriving DecidableEq, Repr, ToJson

def compareDuty (literal guide other : Bool) :=
  if other then Finding.required else if literal != guide then .review
  else if guide then .required else .noIdentifiedDuty

theorem conflict_never_excuses (code guide other : Bool) (disputed : code ≠ guide) :
    compareDuty code guide other ≠ .noIdentifiedDuty := by
  cases code <;> cases guide <;> cases other <;> simp_all [compareDuty]

structure DutyReturn where
  federalLimit : Nat
  federalLiteral6012f : Bool
  federalInstructions : Bool
  federal : Finding
  stateLimits : Cutoffs
  stateDependentLimit : Option Nat
  trigger18501 : Bool
  positiveLiabilityBeforeRefundables : Bool
  file540 : Bool
  possibleFederalRefund : Nat
  possibleStateRefund : Nat
  owner : Personal.Output
  deriving Repr, ToJson

def withWages (w : WagesOnly) : Except String DutyReturn := do
  let x := w.first
  let y := w.jointSpouse
  let couple := y.isSome
  let dep := w.canClaimFirstAsDependent
  let bad := fun t : Worker => t.ageUnderFilingRules < 18 || t.ageUnderFilingRules > 120 ||
    t.withheldFederal+t.withheldCA > t.wages
  if !w.verifiedFullYearDomesticWagesSSNsAgesAndNoSpecialDuties || bad x || y.any bad ||
    (dep && (couple || w.claimCalEITCIfEligible)) then
    throw "Only ordinary adults with no dependents, single or jointly filing in the same household. Verify all other Chart C grounds, no special deductions, residency and credit qualifications."
  let q : Worker := y.getD ⟨0,false,0,0,0⟩
  let status := if couple then Filing.mfj else .single
  let sum := x.wages + q.wages
  let h : Household := {
    filing := status, head := ⟨x.ageUnderFilingRules,x.blind⟩,
    spouse := y.map (fun t => ⟨t.ageUnderFilingRules,t.blind⟩),
    wages := sum, wagesSpouse := q.wages, canBeClaimedAsDependent := dep}
  let earned := if w.claimCalEITCIfEligible then
    some ({
           earned := sum,compensation := sum,daysInCalifornia := 365,
           investments := 0,qualifyingChildren := 0} : California.EarnedClaim) else none
  let ca : California.Facts := {California.Examples.resident 0 with claims := {earned}}
  let inp : Personal.Input := {
    base := {year := 2025,unresolved := [],household := h,california := ca},
    credits := {ineligibleForEIC := dep}}
  let t ← Personal.calculate inp
  let us := t.federal.line
  let state := t.california
  let limit := us.standardDeduction.toNat
  let check := fun a b => incomeDuty ⟨20250101,a,b,couple,limit,limit,couple,couple,false,false⟩
  let literal := check x.wages q.wages || (couple && check q.wages x.wages)
  let senior := fun s : Worker => if s.ageUnderFilingRules ≥ 65 then 1 else 0
  let seniorCount := senior x + senior q
  let ageBlind := senior x + if x.blind then 1 else 0
  let fed := if dep then dependentLimit false ageBlind sum else adultThreshold status seniorCount false
  let guide := if dep then chartB false false ageBlind sum 0 else chartA sum fed
  let c := limits couple seniorCount 0
  let extra := if dep then some state.standardDeduction.toNat else none
  let has := overState ⟨true,couple,seniorCount,0,sum,state.worldAGI,x.wages,extra⟩
  let positive := decide (state.totalTax > 0)
  return ⟨fed,literal,guide,compareDuty literal guide (us.additionalMedicare > 0 || us.amt > 0),
    c,extra,has,positive,has || positive,
    ((x.withheldFederal:Int)+q.withheldFederal-us.netTax).toNat,
    ((x.withheldCA:Int)+q.withheldCA-state.netTax).toNat,t⟩

-- No withholding or voluntary CalEITC claim. The wage earner
-- is too young for federal EIC without a qualifying child.
def wageOnly (n : Nat) : WagesOnly := ⟨⟨23,false,n,0,0⟩,none,false,true,false⟩
def seekRefund := {wageOnly 15749 with claimCalEITCIfEligible := true}

set_option maxRecDepth 100000 in
theorem zero_state_tax_still_file :
    (withWages (wageOnly 18353)).toOption.map (fun r => (r.owner.california.netTax,r.file540)) = some (0,false) ∧
    (withWages (wageOnly 18354)).toOption.map (fun r => (r.owner.california.netTax,r.file540)) = some (0,true) := by decide +kernel

end TaxLaw.Returns
