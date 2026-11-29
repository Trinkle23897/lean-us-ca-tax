import TaxLaw.ExcessFund
namespace TaxLaw.Elections
open Lean SourceReading
open TaxCode.Individual

inductive BaseYear where
  | base22 | base23 | base24
  deriving DecidableEq, Repr, ToJson
-- Schedule J lines 8, 12, 16. The upper bounds for single and
-- married-separate differ in the highest band.
def thresholds : BaseYear → Filing → List Nat
  | .base22,.mfj | .base22,.qss => [20550,83550,178150,340100,431900,647850]
  | .base23,.mfj | .base23,.qss => [22000,89450,190750,364200,462500,693750]
  | .base24,.mfj | .base24,.qss => [23200,94300,201050,383900,487450,731200]
  | .base22,.hoh => [14650,55900,89050,170050,215950,539900]
  | .base23,.hoh => [15700,59850,95350,182100,231250,578100]
  | .base24,.hoh => [16550,63100,100500,191950,243700,609350]
  | .base22,f => [10275,41775,89075,170050,215950,if f == .mfs then 323925 else 539900]
  | .base23,f => [11000,44725,95375,182100,231250,if f == .mfs then 346875 else 578125]
  | .base24,f => [11600,47150,100525,191950,243725,if f == .mfs then 365600 else 609350]
def historicalCents (year : BaseYear) (f : Filing) (n : Nat) :=
  let extra := (thresholds year f).zip [2,10,2,8,3,2]
  10*n+(extra.map (fun (floor,rate) => (n-floor)*rate)).sum
structure BaseReturn where
  filing : Filing
  taxableAfterPriorSchedules : Int
  taxAfterPriorSchedules : Nat
  deriving Repr, ToJson, FromJson
structure Farmer where
  person : Personal.Input
  individualQualifiedFarmerOrFisher : Bool
  taxableFromEligibleSourcesExcludingLand : Nat
  allocate : Nat
  y2022 : BaseReturn
  y2023 : BaseReturn
  y2024 : BaseReturn
  yearsOrdinaryNoOtherTaxOrCreditDependence : Bool
  deriving Repr, ToJson, FromJson
def increasedTax (y : BaseYear) (a : BaseReturn) (third : Nat) : Int :=
  let amount := (a.taxableAfterPriorSchedules+third).toNat
  let increased := (historicalCents y a.filing amount+50)/100
  (increased:Int)-a.taxAfterPriorSchedules
structure FarmChange where
  line4 : Int
  baseYearChanges : List Int
  line23 : Int
  deriving Repr, ToJson, DecidableEq
def scheduleJ (x : Farmer) (income : Nat) : FarmChange :=
  let u := x.allocate/3
  let t := [increasedTax .base22 x.y2022 u,increasedTax .base23 x.y2023 u,increasedTax .base24 x.y2024 u]
  let p := C.line16Tax x.person.base.household.filing (↑(income-x.allocate))
  ⟨p,t,max 0 (p+t.sum)⟩
def canAverage (x : Farmer) (ti : Nat) :=
  x.individualQualifiedFarmerOrFisher && x.yearsOrdinaryNoOtherTaxOrCreditDependence &&
  x.allocate > 0 && x.allocate ≤ min ti x.taxableFromEligibleSourcesExcludingLand && x.allocate%3 == 0
def selectedIncome : Article "US:1301" :=
  ⟨direct (fun x : Farmer × Nat => canAverage x.1 x.2) (fun x => scheduleJ x.1 x.2)⟩
theorem fully_spread (x : Farmer) (income : Nat) (ok : canAverage x income) :
    income-x.allocate+3*(x.allocate/3) = income := by
  simp [canAverage] at ok; omega

-- Under §55(c)(2) use the unaveraged regular tax to calculate
-- incremental AMT. No second credit-limitation computation here.
structure Averaged where
  direct : Personal.Output
  averaged : FarmChange
  federalWithJ : Int
  bothWithJ : Int
  difference : Int
  deriving Repr, ToJson
def farmReturn (x : Farmer) : Except String Averaged := do
  let p := x.person
  let r ← Personal.calculate p
  let u := r.federal.line
  if !canAverage x u.taxableIncome.toNat || !Markets.supported p || u.nonrefundableCredits != 0 ||
     u.refundableCredits != 0 || u.regularTax != C.line16Tax p.base.household.filing u.taxableIncome then
    throw "Schedule J needs three confirmed ordinary base returns, no special rates, credits or other overrides, and elected dollars divisible by three. Reconcile prior J and negative bases first."
  let j := scheduleJ x u.taxableIncome.toNat
  let change := j.line23-u.regularTax
  return ⟨r,j,u.netTax+change,r.netTax+change,change⟩
def fish (adjusted2022 : Int) : Farmer :=
  ⟨Markets.pay 271500,true,130000,120000,
   ⟨.single,adjusted2022,0⟩,⟨.single,0,0⟩,⟨.single,0,0⟩,true⟩
end TaxLaw.Elections
