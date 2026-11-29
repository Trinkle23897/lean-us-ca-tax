import TaxLaw.TaxDeduction
import TaxLaw.PersonalChecks

namespace TaxLaw.Mutual
open Lean SourceReading

structure Quarter where
  assets : Nat
  exemptObligations : Nat
  otherRIC : Nat
  deriving Repr, FromJson, ToJson

structure Filing where
  quarters : List Quarter
  fundIncomeExempt : Nat
  disallowedCostsAndPremium : Nat
  reportedAggregate : Nat
  /-- None for a calendar tax year. -/
  reportedPostDecember : Option Nat
  paidPostDecember : Bool
  individualReported : Nat
  deriving Repr, FromJson, ToJson

def eligible (x : Filing) :=
  x.quarters.all (fun q => 2*q.exemptObligations ≥ q.assets) ||
  x.quarters.all (fun q => 2*q.otherRIC ≥ q.assets)

def coherent (x : Filing) :=
  x.quarters.length == 4 && x.quarters.all (fun q => q.assets > 0 &&
    q.exemptObligations+q.otherRIC ≤ q.assets) &&
  x.individualReported ≤ x.reportedAggregate &&
  x.reportedPostDecember.all (fun d => d ≤ x.reportedAggregate &&
    x.individualReported ≤ (if x.paidPostDecember then d else x.reportedAggregate-d))

def excess (x : Filing) := x.reportedAggregate - (x.fundIncomeExempt-x.disallowedCostsAndPremium)

def usePost (x : Filing) := x.reportedPostDecember.any (fun d => d ≥ excess x)

def denominator (x : Filing) :=
  if usePost x then x.reportedPostDecember.getD 0 else x.reportedAggregate

def corrected (x : Filing) :=
  let n := x.individualReported
  let d := denominator x
  if !eligible x then 0
  else if (usePost x && !x.paidPostDecember) || excess x == 0 then n
  else if d == 0 then 0
  else min n ((2*n*(d-excess x)+d)/(2*d))

def exemption := direct coherent corrected
def federal : Article "US:852" := ⟨exemption⟩
def california : Article "CA:17145" := ⟨exemption⟩

theorem protected_early (x : Filing) (e : eligible x = true) (p : usePost x = true)
    (h : x.paidPostDecember = false) : corrected x = x.individualReported := by
  simp [corrected,p,e,h]

theorem portfolio_limit (x : Filing) : corrected x ≤ x.individualReported := by
  unfold corrected
  dsimp only
  repeat' split
  all_goals omega

-- State nonapplication of federal sections does not itself determine
-- whether the particular issue is independently exempt under state law.
def exemptByFederalRule (n : Nat) := n == 103 || (n ≥ 141 && n ≤ 150)
def overrides : Article "CA:17143" := ⟨direct exemptByFederalRule (fun _ => false)⟩
def authority : Article "CA:17141" := ⟨direct (fun x : Bool × Nat => x.1) Prod.snd⟩

/-- Supplied number is the signed gain or loss. A blanket exemption
    of issuance/transfer/interest alone does not remove it. -/
def transferLanguage := direct (fun x : Bool × Int => x.1) Prod.snd
def gain : Article "CA:17133.5" := ⟨transferLanguage⟩
def corporateGain : Article "CA:24314" := ⟨transferLanguage⟩
def recovered : Article "CA:24310" := ⟨direct (fun _ => true) SALT.consequences⟩

structure Account where
  income : Personal.Input
  /-- One ordinary dividend, no capital gain, qualified dividend,
      PAB preference, or other varying federal or state component. -/
  verifiedWrittenNoncapitalAndOrdinaryOnly : Bool
  gross : Nat
  us : Filing
  ca : Filing
  deriving Repr, FromJson, ToJson

structure Result where
  usPass : Bool
  caPass : Bool
  federalExempt : Nat
  stateExempt : Nat
  adjustment : Int
  owner : Personal.Output
  deriving Repr, ToJson

def payment (x : Account) : Except String Result := do
  let r := x.income
  let h := r.base.household
  let s := r.base.california
  let sameValues := fun a : Filing => a.quarters.map fun q => (q.assets,q.otherRIC)
  if !x.verifiedWrittenNoncapitalAndOrdinaryOnly || !coherent x.us || !coherent x.ca ||
    sameValues x.us != sameValues x.ca || x.us.paidPostDecember != x.ca.paidPostDecember ||
    x.us.reportedPostDecember.isSome != x.ca.reportedPostDecember.isSome ||
    x.us.individualReported > x.gross || x.ca.individualReported > x.gross then
    throw "Use consistent RIC or series values at each quarter end and written exempt-interest reports"
  if s.residence.source?.isSome || r.investment.isSome || r.child.isSome ||
    h.taxExemptInterest != 0 || h.ordinaryDividends != 0 ||
    s.adjustments.otherSubtractions + s.adjustments.otherAdditions +
      s.adjustments.otherStateMunicipalInterest != 0 then
    throw "Review dividend character and duplicate income, state and AMT entries"
  let a := corrected x.us
  let b := corrected x.ca
  let delta := (a:Int)-b
  let base := {r.base with
    household := {h with ordinaryDividends := x.gross-a, taxExemptInterest := a},
    california := {s with adjustments := Personal.supportAdjustment s.adjustments delta}}
  let y ← Personal.calculate {r with base}
  return ⟨eligible x.us,eligible x.ca,a,b,delta,y⟩

def reporting (fourth : Nat) : Filing :=
  ⟨(List.replicate 3 ⟨100000,70000,0⟩) ++ [⟨100000,fourth,0⟩],
    100000,0,100000,none,false,6000⟩
def dividend (last : Nat) : Account :=
  ⟨Cases.baseline,true,9000,{reporting 70000 with individualReported := 9000},reporting last⟩

set_option maxRecDepth 100000
theorem quarter_end :
    let a := fun n => (payment (dividend n)).toOption.map
      (fun c => (c.owner.federal.line.agi,c.owner.california.worldAGI))
    a 50000 = some (100000,103000) ∧ a 49999 = some (100000,109000) := by decide +kernel

theorem december_priority :
    let v := {reporting 50000 with reportedPostDecember := some 20000, fundIncomeExempt := 90000}
    corrected v = 6000 ∧ corrected {v with paidPostDecember := true} = 3000 ∧
    corrected {v with reportedPostDecember := none} = 5400 := by decide +kernel

end TaxLaw.Mutual
