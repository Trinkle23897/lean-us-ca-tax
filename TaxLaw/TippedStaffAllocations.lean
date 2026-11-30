import TaxLaw.EmployeeStatements

namespace TaxLaw.BusinessCreditsLaw
open Lean

/-- Staff minutes already aggregate related establishments under
    the regulation and omit corporate owners with at least 50%.
    For new operations, array position zero is January. -/
structure StaffingMonth where
  minutes : Nat
  businessDays : Nat
  deriving Repr, ToJson, FromJson

inductive StaffYear where
  | established (busiest slowest : StaffingMonth)
  | opening (monthsFromJanuary : List StaffingMonth)
  deriving Repr, ToJson, FromJson

def largeFirstYear : List StaffingMonth → Bool
  | a::b::xs => (a.businessDays>0 && b.businessDays>0 &&
    a.minutes>4800*a.businessDays && b.minutes>4800*b.businessDays) || largeFirstYear (b::xs)
  | _ => false

structure TipRecipient where
  directlyTipped : Bool
  reportedCents : Nat
  assignableSalesCents : Nat := 0
  minutes : Nat := 0
  agreedShare : Nat := 0
  deriving Repr, ToJson, FromJson

inductive ShareBasis where
  | grossReceipts | employeeHours | validGoodFaithAgreement
  deriving Repr, DecidableEq, ToJson, FromJson

/-- One permitted allocation period, with disjoint carryout and
    10%-service groups. Charged receipts and charged tips are net
    of those exclusions. Aggregation for Form 8027 uses the same
    allocation periods throughout the calendar year. -/
structure RestaurantSales where
  start : California.Date
  staffing : StaffYear
  foodBeveragesOnPremises : Bool
  customaryTips : Bool
  allCents : Nat
  carryoutCents : Nat
  serviceAtLeastTenCents : Nat
  chargedWithTipsCents : Nat
  chargedTipsCents : Nat
  servicePayUnderTenCents : Nat
  employees : List TipRecipient
  basis : ShareBasis
  allMinutes : Nat
  businessDays : Nat
  approvedRateBP : Option Nat := none
  cpeo : Bool := false
  allocationBasisAndStaffingVerified : Bool
  deriving Repr, ToJson, FromJson

def netTipReceipts (x : RestaurantSales) := x.allCents-x.carryoutCents-x.serviceAtLeastTenCents

def staffThreshold (x : RestaurantSales) : Option Bool := do
  match x.staffing with
  | .established largest smallest =>
    let prior : Payroll.Dining :=
      ⟨true,largest.minutes,largest.businessDays,smallest.minutes,smallest.businessDays,
       0,0,x.approvedRateBP,0,0,0,0,false,true⟩
    guard (Payroll.validRestaurant prior)
    return prior.dailyHourNumerator2024 > 80*prior.dailyHourDenominator2024
  | .opening ms =>
    guard (ms.length+1 ≥ x.start.month && ms.length ≤ 12 &&
      ms.all (fun m => m.businessDays ≤ 31 && (m.businessDays > 0 || m.minutes == 0)))
    return largeFirstYear (ms.take (x.start.month-1))

def shortfallWeights (x : RestaurantSales) (directMinimum : Nat) : Option (List Nat) := do
  let xs := x.employees
  let take := match x.basis with
    | .grossReceipts => TipRecipient.assignableSalesCents
    | .employeeHours => TipRecipient.minutes
    | .validGoodFaithAgreement => TipRecipient.agreedShare
  let share := fun (p : TipRecipient) => if p.directlyTipped then take p else 0
  let weight := xs.map share
  let denom := weight.sum
  guard (denom > 0)
  match x.basis with
  | .grossReceipts => guard (denom ≤ netTipReceipts x)
  | .employeeHours =>
    guard ((xs.map (·.minutes)).sum ≤ x.allMinutes && x.allMinutes < x.businessDays*12000)
  | .validGoodFaithAgreement => pure ()
  if x.basis == .validGoodFaithAgreement then return weight
  return xs.map (fun p => directMinimum*share p - denom*p.reportedCents)

/-- Differences of rounded cumulative entitlements keep allocations
    balanced to the cent, in payroll order, including zero shares.
    The separately rounded dollar column is for the Form 8027
    whole-dollar example. -/
def shareInCents (amount allShare cumulative : Nat) : List Nat → List Nat
  | [] => []
  | a::xs =>
    let after := cumulative+a
    let priced := fun n => (amount*n+allShare/2)/allShare
    (priced after-priced cumulative) :: shareInCents amount allShare after xs

theorem cent_allocations_preserve_running_total (amount total previous : Nat) (shares : List Nat) :
    (shareInCents amount total previous shares).sum + (amount*previous+total/2)/total =
    (amount*(previous+shares.sum)+total/2)/total := by
  induction shares generalizing previous with
  | nil => simp [shareInCents]
  | cons a xs ih =>
    have increase : (amount*previous+total/2)/total ≤ (amount*(previous+a)+total/2)/total :=
      Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left amount (by omega)) _)
    have tail := ih (previous+a)
    simp only [shareInCents,List.sum_cons,← Nat.add_assoc]
    omega

structure RestaurantAllocation where
  large : Bool
  minimumCents : Nat
  reported : Nat
  distributeCents : Nat
  eachPerson : List Nat
  individuallyRoundedDollars : List Nat
  deriving DecidableEq, Repr, ToJson

def allocateTippedStaff (x : RestaurantSales) : Option RestaurantAllocation := do
  let receipts := netTipReceipts x
  guard (x.start.valid && x.start.year == 2025 && x.businessDays>0 && x.businessDays≤365 &&
    x.allocationBasisAndStaffingVerified && x.carryoutCents+x.serviceAtLeastTenCents ≤ x.allCents &&
    x.chargedWithTipsCents ≤ receipts && x.approvedRateBP.all (fun p => 200 ≤ p && p < 800))
  let employees ← staffThreshold x
  let large := employees && x.foodBeveragesOnPremises && x.customaryTips
  let reported := (x.employees.map (·.reportedCents)).sum
  let minimum := if large then payrollPercent receipts (x.approvedRateBP.getD 800) else 0
  let due := minimum-reported
  if due == 0 then
    let zero := List.replicate x.employees.length 0
    return ⟨large,minimum,reported,0,zero,zero⟩
  let indirect := ((x.employees.filter (!·.directlyTipped)).map (·.reportedCents)).sum
  let shares ← shortfallWeights x (minimum-indirect)
  guard (shares.sum>0)
  let balance := shareInCents due shares.sum 0 shares
  let denom := shares.sum*100
  let whole := shares.map (fun n => (due*n+denom/2)/denom)
  return ⟨true,minimum,reported,due,balance,whole⟩

/-- The six direct servers and the indirect group in the 2025
    instructions for Form 8027, Example for Line 7b. -/
def sampleRestaurant : RestaurantSales :=
  let direct := fun tips receipts =>
    TipRecipient.mk true (100*tips) (100*receipts) 0 0
  {start := ⟨2025,1,1⟩,staffing := .established ⟨144000,20⟩ ⟨60001,25⟩,
   foodBeveragesOnPremises := true,customaryTips := true,allCents := 13000000,
   carryoutCents := 1000000,serviceAtLeastTenCents := 2000000,chargedWithTipsCents := 6900000,
   chargedTipsCents := 500000,servicePayUnderTenCents := 10000,
   employees := [direct 1080 18000,direct 880 16000,direct 1810 23000,
                 direct 800 17000,direct 450 12000,direct 680 14000,⟨false,50000,0,0,0⟩],
   basis := .grossReceipts,allMinutes := 120000,businessDays := 20,
   allocationBasisAndStaffingVerified := true}

theorem form8027_reconciles_fractional_shares :
    (allocateTippedStaff sampleRestaurant).map (fun r =>
      (r.reported,r.distributeCents,r.eachPerson.sum,r.individuallyRoundedDollars)) =
      some (620000,180000,180000,[258,306,0,454,430,353,0]) ∧
    (allocateTippedStaff {sampleRestaurant with
      staffing := .established ⟨144000,20⟩ ⟨60000,25⟩}).map (·.large) = some false ∧
    (allocateTippedStaff {sampleRestaurant with approvedRateBP := some 199}).isNone = true :=
  by decide +kernel

def newDiningMonth (month : Nat) : RestaurantSales :=
  {sampleRestaurant with
    start := ⟨2025,month,1⟩,staffing := .opening [⟨48000,10⟩,⟨48001,10⟩,⟨48001,10⟩]}

theorem two_busy_months_before_registration :
    (allocateTippedStaff (newDiningMonth 3)).map (·.large) = some false ∧
    (allocateTippedStaff (newDiningMonth 4)).map (·.large) = some true := by decide +kernel

end TaxLaw.BusinessCreditsLaw
