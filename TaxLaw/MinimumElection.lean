import TaxLaw.MinimumItems

namespace TaxLaw.Alt
open SourceReading
open California (Date)

inductive Expense where
  | circulation | researchDomestic | researchForeign | drilling | development | exploration
  deriving DecidableEq

def isResearch (k : Expense) := k == .researchDomestic || k == .researchForeign

def qualified2025 (k : Expense) := k != .researchForeign

def months (k : Expense) : Nat :=
  if k = .circulation then 36 else if k = .drilling then 60 else 120

/-- Cumulative allocation rounded to nearest unit. For annual
    amortization, 'monthsTaken' is a multiple of twelve. For IDC
    begin with the calendar month of payment or accrual. -/
def passed (k : Expense) (first : Date) (current : Nat) :=
  let firstMonth := if k = .drilling then first.month else 1
  min (months k) (12*(current+1) - (12*first.year+firstMonth-1))

def elapsed (k : Expense) (amount count : Nat) := (amount*min count (months k)+months k/2)/(months k)

def allocate (k : Expense) (amount : Nat) (first : Date) (yr : Nat) :=
  let past := elapsed k amount (passed k first (yr-1))
  let cum := elapsed k amount (passed k first yr)
  (cum-past,amount-cum)

def amountElected (ownerSeparately validElection revoke consent : Bool) (requested eligible : Nat) :=
  if ownerSeparately && validElection && !(revoke && consent) then min requested eligible else 0

def amtSpecial (k : Expense) (material : Bool) :=
  k != .drilling && !(material && isResearch k)

def lossYear165 (unamortized lossIfCapitalized : Nat) := min unamortized lossIfCapitalized

structure Spend where
  k : Expense
  paidOrIncurred : Date
  otherwiseDeductible : Nat
  electedByOwner : Nat
  material : Bool
  returnYear : Nat

structure Allocation where
  deductBoth : Nat
  futureBoth : Nat
  regularOnlyRemainingCosts : Nat
  separateMinimumNow : Nat
  minimumFuture : Nat
  checkIDCPreference : Nat
  deriving DecidableEq

/-- 2025 expenditures ordinarily deductible in the year made
    before §291. Either use the special election in both systems
    or make the separate §56 adjustment only on the balance. -/
def costYear (s : Spend) : Allocation :=
  let elected := min s.electedByOwner s.otherwiseDeductible
  let other := s.otherwiseDeductible-elected
  let both := allocate s.k elected s.paidOrIncurred s.returnYear
  let left := if s.returnYear = 2025 then other else 0
  let regularAMT := if amtSpecial s.k s.material then allocate s.k other s.paidOrIncurred s.returnYear
    else (left,0)
  ⟨both.1,both.2,left,regularAMT.1,regularAMT.2,if s.k = .drilling then left else 0⟩

def costMayRun (s : Spend) :=
  qualified2025 s.k && s.paidOrIncurred.valid2025 && s.electedByOwner ≤ s.otherwiseDeductible && s.returnYear ≥ 2025

theorem drilling_period :
    let endOfYear := Date.mk 2025 12 20
    allocate .drilling 60000 endOfYear 2025 = (1000,59000) ∧
      allocate .drilling 60000 endOfYear 2030 = (11000,0) ∧
      allocate .circulation 60000 endOfYear 2025 = (20000,40000) := by decide +kernel

theorem no_double_amortization (s : Spend) (full : s.electedByOwner = s.otherwiseDeductible) :
    (costYear s).separateMinimumNow = 0 ∧ (costYear s).checkIDCPreference = 0 := by
  simp [costYear,full,allocate,elapsed]

def simplifiedForeign (previous firstClaimInOrAfter1998 filed revoke consent : Bool) :=
  (previous && !(revoke && consent)) || (firstClaimInOrAfter1998 && filed)

/-- Single already adjusted basket. Foreign-source income
    uses regular rules only if the simplified election applies. -/
def amtFTC (ca elected : Bool) (netForeignAlternative netForeignRegular totalAMTI preCredit taxes : Nat) :=
  let foreign := if elected then netForeignRegular else netForeignAlternative
  if ca || totalAMTI == 0 then 0
  else min taxes ((preCredit * min foreign totalAMTI + totalAMTI/2)/totalAMTI)

def companyQualifiedCA (code : Nat) :=
  if code = 173 then some 24364 else if code = 263 then some 24423 else (none : Option Nat)

def caForeign : Article "CA:23459" :=
  ⟨direct (fun _ : Nat => true) (fun code => (false,false,companyQualifiedCA code))⟩

theorem no_state_amt_ftc (e : Bool) (a b c tax paid : Nat) :
    amtFTC true e a b c tax paid = 0 := by simp [amtFTC]

end TaxLaw.Alt
