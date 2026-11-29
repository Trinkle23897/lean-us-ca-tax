import TaxLaw.LeaveCredits
namespace TaxLaw.Payroll
open SourceReading Lean
inductive Relative where
  | unrelated | spouse | child
  | parent (childLivingWithNeedsCareOrUnder18 noAvailableSpouseStatutoryTest : Bool)
  deriving Repr, ToJson, FromJson
structure HomePay where
  relation : Relative
  age : Nat
  minorPrimaryOccupationNotStudent : Bool
  cash : Nat
  noncashValueEDD : Nat
  federalIncomeWithheld : Nat
  employerWithholdingCreditOrNotExempt6654e : Bool
  onePaymentThisYearNoPriorNewUIAllEligibilityAndFamilyVerified : Bool
  deriving Repr, ToJson, FromJson
def homeFICA (x : HomePay) :=
  x.cash ≥ 2800 && (x.age ≥ 18 || x.minorPrimaryOccupationNotStudent) &&
    match x.relation with
    | .spouse => false
    | .child => decide (x.age ≥ 21)
    | .parent a b => a && b
    | .unrelated => true
def familyOutside (x : HomePay) (ageCutoff : Nat) :=
  match x.relation with
  | .spouse | .parent .. => true
  | .child => decide (x.age < ageCutoff)
  | .unrelated => false
def mustFUTA (x : HomePay) := x.cash ≥ 1000 && !familyOutside x 21
structure HomeTax where
  ssAndHICents : Nat
  additionalHeldCents : Nat
  futaCents : Nat
  remitScheduleHCents : Nat
  through6654Cents : Nat
  fileH : Bool
  eddSDIBase : Nat
  eddUIBase : Nat
  sdiCents : Nat
  uiAndTrainingCents : Nat
  employerShareOnlyCents : Nat
  deriving Repr, ToJson
def homeTaxes (x : HomePay) : HomeTax :=
  let w := if homeFICA x then x.cash else 0
  let full := tax (min 176100 w) 1240 + tax w 290
  let add := Wages.cumulativeWithholding w
  let edd := if x.cash ≥ 750 && !familyOutside x 18 then x.cash+x.noncashValueEDD else 0
  let state := if x.cash ≥ 1000 then min 7000 edd else 0
  let ca := tax state 340+tax state 10
  let federal := if mustFUTA x then (credit (paidCA x.cash 340)).netCents else 0
  let total := full+add+federal+100*x.federalIncomeWithheld
  ⟨full,add,federal,total,if x.employerWithholdingCreditOrNotExempt6654e then total else 0,
   homeFICA x || mustFUTA x || x.federalIncomeWithheld > 0,
   edd,state,tax edd 120,ca,full-basic ⟨w,w⟩+ca+federal⟩
def validHome (x : HomePay) :=
  let t := homeTaxes x
  x.onePaymentThisYearNoPriorNewUIAllEligibilityAndFamilyVerified &&
  x.age > 0 && x.age ≤ 120 && (x.age < 18 || !x.minorPrimaryOccupationNotStudent) &&
  t.remitScheduleHCents+t.sdiCents+t.uiAndTrainingCents ≤ 100*x.cash+t.employerShareOnlyCents
def annualHome : Article "US:3510" :=
  ⟨direct (fun q => validHome q && (homeTaxes q).fileH)
     (fun q => (20260415,false,(homeTaxes q).through6654Cents))⟩
def payHome (x : HomePay) : Except String HomeTax :=
  if validHome x then .ok (homeTaxes x) else
   .error "One quarter, one employee, same age bracket all year, no prior, no gross-up. CA and federal family tests, taxable valuation, new UI and any withholding agreement required."
def hire (pay : Nat) (other := 0) : HomePay :=
  ⟨.unrelated,25,false,pay,other,0,true,true⟩
def hireChild (age : Nat) : HomePay := {hire 2800 with age, relation := .child}
def hireParent (care : Bool) : HomePay := {hire 2800 with age := 70,relation := .parent care true}
theorem thresholds_differ :
    (homeTaxes (hire 749 300)).eddSDIBase = 0 ∧
    (homeTaxes (hire 750 75)).eddSDIBase = 825 ∧
    (homeTaxes (hireChild 18)).fileH = false ∧
    (homeTaxes (hireChild 18)).eddUIBase = 2800 ∧
    (homeTaxes (hireChild 21)).fileH = true := by decide +kernel
theorem no_estimated (x : HomePay)
    (excepted : x.employerWithholdingCreditOrNotExempt6654e = false) :
    (homeTaxes x).through6654Cents = 0 := by simp [homeTaxes,excepted]
end TaxLaw.Payroll
