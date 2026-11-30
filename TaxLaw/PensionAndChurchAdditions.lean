import TaxLaw.PensionDollarAndCompensationLimits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
inductive SupplementRule where
  | ordinary | disability (paidAtOldRate : Nat) (vested electionForNonhigh allForSpecifiedPeriod : Bool)
  | annuity403 (includible : Nat)
  | church403 (includible usedBefore : Nat) (elect overseas : Bool) (separateAGI : Int)
  deriving Repr, ToJson, FromJson

structure AdditionInputs where
  employer : Nat
  employee : Nat
  forfeitures : Nat
  compensationIncludingDeferred : Nat
  terms : SupplementRule := .ordinary
  noncountedEmployee : Nat := 0
  separateMedical : Nat := 0
  separate664Gift : Nat := 0
  leveragedESOP : Bool := false
  deductible404a9 : Nat := 0
  highEmployeeShare : Nat := 0
  loanSecuritiesForfeited : Nat := 0
  interestAllocation : Nat := 0
  difficultyCare : Nat := 0
  exclusionsAndAggregationVerified : Bool
  deriving Repr, ToJson, FromJson

def measuredComp415 (x : AdditionInputs) :=
  match x.terms with
  | .ordinary => x.compensationIncludingDeferred
  | .disability c vested elect allCovered =>
    if vested && (elect || allCovered) then c else x.compensationIncludingDeferred
  | .annuity403 c | .church403 c .. => c

/-- 26 CFR §1.415(c)-1(d), including its missionary example. Only the excess
    over the ordinary or overseas allowance consumes the lifetime limit. -/
def annualSupplement (x : AdditionInputs) (care : Nat) : Nat × Nat :=
  let base := EmployeePlan.annualCeiling (measuredComp415 x + care)
  match x.terms with
  | .church403 _ used elect overseas agi =>
    let b := if overseas && agi ≤ 17000 then max base 3000 else base
    (b, if elect then max b (min 10000 (b+(40000-used))) else b)
  | _ => (base,base)

def esopExempt415 (x : AdditionInputs) :=
  x.leveragedESOP && 3*x.highEmployeeShare ≤ x.deductible404a9

def subjectAnnualAmount (x : AdditionInputs) :=
  x.employer + x.employee + x.forfeitures - x.noncountedEmployee -
    (if esopExempt415 x then x.loanSecuritiesForfeited+x.interestAllocation else 0)

structure AdditionLimit where
  excessContributions : Nat
  excessGratuitous : Nat
  churchLifetimeCharge : Nat
  participantBasisIncrease : Nat
  deriving DecidableEq

def measuredAnnualAdditions (x : AdditionInputs) : Option AdditionLimit := do
  guard (x.exclusionsAndAggregationVerified && x.noncountedEmployee ≤ x.employee &&
    x.loanSecuritiesForfeited ≤ x.forfeitures && x.interestAllocation ≤ x.employer &&
    x.highEmployeeShare ≤ x.deductible404a9)
  let part := x.employee-x.noncountedEmployee
  let plus := annualSupplement x x.difficultyCare
  let without := annualSupplement x 0
  let base := subjectAnnualAmount x
  let permitted := min base (min (70000-x.separateMedical) plus.2)
  let excess := (base-permitted)+(x.separateMedical-70000)
  return ⟨excess,x.separate664Gift-EmployeePlan.annualCeiling (measuredComp415 x+x.difficultyCare),
    permitted-plus.1,min part (permitted-without.2)⟩

def additionLimitRows (x : AdditionInputs) : List Finding :=
  let extra := measuredAnnualAdditions x
  let cap := annualSupplement x x.difficultyCare
  let esop := esopExempt415 x
  let db := match x.terms with | .disability .. => true | _ => false
  let isChurch := match x.terms with | .church403 .. => true | _ => false
  let annuity := match x.terms with | .annuity403 .. | .church403 .. => true | _ => false
  let church := instructionIf isChurch
  let disabled := instructionIf db
  let special := instructionIf (x.difficultyCare > 0)
  let rule := instructionIf true
  [optionalAmount (extra.map (·.excessContributions)) ++ reviewIf extra.isNone "Check additions, special exclusions, controlled plans and compensation.",
   amountIf true 70000,
   amountIf true cap.2,
   amountIf true (subjectAnnualAmount x+x.separateMedical),
   amountIf true x.employer,
   amountIf true (x.employee-x.noncountedEmployee),
   amountIf true x.forfeitures,
   amountIf true x.separateMedical ++ rule "Exclude rollovers and excludable §408(k)(6) contributions. Specified retiree medical amounts count solely against dollar cap.",
   amountIf true (measuredComp415 x),
   amountIf true x.compensationIncludingDeferred,
   rule "Substitute §401(c)(2) earned income computed without §911.",
   disabled "Test replacement compensation.",
   disabled "§22(e)(3) permanent total disability.",
   disabled "Require non-highly-compensated status unless all covered.",
   disabled "Require employer election unless all covered.",
   amountIf db (measuredComp415 x) ++ disabled "Use preceding pay rate where vested. Continuation for all disabled for fixed or determinable period dispenses with status and election.",
   rule "Include elective amounts in compensation.",
   rule "Add §402(g)(3) deferrals.",
   rule "Add elective exclusions under §§125, 132(f)(4), 457.",
   amountIf annuity (measuredComp415 x) ++ instructionIf annuity "Use §403(b)(3) includible compensation.",
   rule "Former special limitations repealed.",
   rule "Former special limitations repealed.",
   ratioIf (x.leveragedESOP && x.deductible404a9 > 0) x.highEmployeeShare x.deductible404a9,
   amountIf esop x.loanSecuritiesForfeited,
   amountIf esop x.interestAllocation,
   optionalAmount (extra.map (·.excessGratuitous)) ++ rule "Test §664(g)(1) transfer separately.",
   amountIf isChurch cap.2 ++ church "Elect annual alternative up to 10,000.",
   optionalAmount ((extra.map (·.churchLifetimeCharge)).filter (fun _ => isChurch)) ++ church "Excess draws from lifetime 40,000.",
   church "Combine church employment.",
   church "Count all service years.",
   church "Ordained, commissioned or licensed minister.",
   church "Lay employee.",
   church "Aggregate churches, conventions, associations and §414(e)(3)(B)(ii) organizations.",
   church "Combine annuity contributions.",
   amountIf isChurch cap.1 ++ church "Outside U.S. floor 3,000 through separate AGI 17,000 ignoring community property.",
   church "Use regular annual addition definition.",
   church "Apply §414(e) terminology.",
   amountIf true x.difficultyCare,
   special "Participant addition allowed via excluded §131 difficulty payments.",
   optionalAmount (extra.map (·.participantBasisIncrease)),
   special "Additional basis contribution alone preserves qualification."]
end TaxLaw.CorporateEarningsLaw
