import TaxLaw.AgencyFunctions
namespace TaxLaw.Examination
open SourceReading Procedure Merchants Lean
/-- In basis points. The IRS published column is already 120% of
    the annually compounded midterm rate. Start November 2024. -/
def published120 := [445,503,510,543,536,506,493,490,504,488,486,465,460,455]
def twoTenths (bp : Nat) := (bp+10)/20*20
theorem reproduce_table :
    published120.map twoTenths = [440,500,520,540,540,500,500,500,500,480,480,460,460,460] := by decide
theorem within_half_step (bp : Nat) :
    twoTenths bp ≤ bp+10 ∧ bp ≤ twoTenths bp+10 := by unfold twoTenths; omega
structure EstateRemainder where
  valuation : Date
  priorMonthsElected : Nat
  allowableCharitableContributionSomePortion : Bool
  allRequiredInterestsUseSameRate : Bool
  validElectionIfNeeded : Bool
  propertyValueCents : Nat
  fullYears : Nat
  ordinaryUnrestrictedTermCertainNoExceptionsEligibilityAndFactsConfirmed : Bool
  deriving Repr,ToJson,FromJson
def admissible (x : EstateRemainder) :=
 x.valuation.valid2025 && x.allRequiredInterestsUseSameRate &&
 (x.priorMonthsElected == 0 || (x.allowableCharitableContributionSomePortion &&
     x.validElectionIfNeeded && x.priorMonthsElected ≤ 2))
def rate120 (x : EstateRemainder) :=
 if admissible x then published120[x.valuation.month+1-x.priorMonthsElected]? else none
theorem no_charity_shift (x : EstateRemainder)
    (k : x.allowableCharitableContributionSomePortion=false) (h : x.priorMonthsElected≠0) :
    rate120 x = none := by simp [rate120,admissible,k,h]
def estateInterest : Article "US:7520" :=
  ⟨direct admissible (fun x => (rate120 x).map twoTenths)⟩
structure Remainder where
  midterm120BP : Nat
  section7520BP : Nat
  factorMillionths : Nat
  remainderCents : Nat
  residualCents : Nat
  deriving Repr,DecidableEq,ToJson
def rounded (num den : Nat) := (num+den/2)/den
def valued (value term p : Nat) : Remainder :=
 let r := twoTenths p
 let f := rounded (1000000 * 10000^term) ((10000+r)^term)
 let v := rounded (f*value) 1000000
 ⟨p,r,f,v,value-v⟩
private theorem round_limit (n k d : Nat) (h : n ≤ k*d) (pd : 0 < d) :
    rounded n d ≤ k := by
  have step : n+d/2 < (k+1)*d := by rw [Nat.add_mul, Nat.one_mul]; omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pd).mpr step)
theorem reconciles (value term p : Nat) :
   (valued value term p).remainderCents+(valued value term p).residualCents=value := by
  let d := (10000+twoTenths p)^term
  have h : 10000^term ≤ d := Nat.pow_le_pow_left (Nat.le_add_right _ _) term
  have pd : 0 < d := Nat.pow_pos (by omega)
  let f := rounded (1000000 * 10000^term) d
  have k : f ≤ 1000000 := round_limit _ _ _ (Nat.mul_le_mul_left _ h) pd
  have cap : f*value ≤ value*1000000 := by
    rw [Nat.mul_comm value]
    exact Nat.mul_le_mul_right value k
  have v : (valued value term p).remainderCents ≤ value := round_limit _ _ _ cap (by decide)
  change _ + (value-(valued value term p).remainderCents) = value
  omega
def remainder (x : EstateRemainder) : Except String Remainder := do
  if !x.ordinaryUnrestrictedTermCertainNoExceptionsEligibilityAndFactsConfirmed ||
     x.fullYears < 1 || x.fullYears > 100 then
    throw "Ordinary 2025 estate remainder after 1 to 100 full years. Excludes all life contingencies."
  let some p := rate120 x | throw "Verify elections, uniform interest rate and 2025 valuation month."
  return valued x.propertyValueCents x.fullYears p
def transfer (m back : Nat) : EstateRemainder :=
   ⟨⟨2025,m,9⟩,back,true,true,true,100000000,10,true⟩
end TaxLaw.Examination
