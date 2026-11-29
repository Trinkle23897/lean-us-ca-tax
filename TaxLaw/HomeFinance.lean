import TaxLaw.HousingDebt

namespace TaxLaw.Interest
open Lean

/-! A full year with a single constant secured balance, one rate and one
    residence. Investment/business uses need a separate tracing calculation.
    Values are whole dollars. The optional refinancing occurred no later
    than the start of 2025, with no subsequent reduction of principal. -/
structure HomeLoan where
  home : Residence
  spouseHomes : Nat
  dwelling : Dwelling
  security : Security
  loan : Tranche
  valueForEquityLimit : Nat
  interestPaid : Nat
  /-- Allowed for this year under §461(g) BEFORE the mortgage cap. -/
  pointsAllocable : Nat
  premiums : Nat
  oneFullYearLevelLoanAndNoOtherClaim : Bool
  deriving Repr, ToJson, FromJson

def equity (separate : Bool) (balance value acquired : Nat) :=
  min (if separate then 50000 else 100000) (min (balance-acquired) (value-acquired))

theorem equity_maximal (s : Bool) (b v a n : Nat) :
    n ≤ equity s b v a ↔
      n ≤ (if s then 50000 else 100000) ∧ n ≤ b-a ∧ n ≤ v-a := by
  unfold equity; omega

def Split.debts (m : Split) : Mortgage.Debts := ⟨m.grandfather,m.legacy,m.modern⟩
def usLimit (s : Bool) (m : Split) := Mortgage.federal m.debts s
def caLimit (s : Bool) (m : Split) (fmv : Nat) :=
  let a := Mortgage.stateAcquisition m.debts s
  a + equity s m.size fmv a

theorem secured_limits (sep : Bool) (m : Split) (v : Nat) :
    m.grandfather ≤ usLimit sep m ∧ usLimit sep m ≤ caLimit sep m v ∧
      caLimit sep m v ≤ m.size := by
  have h := Mortgage.cap_order m.debts sep
  change m.grandfather ≤ _ ∧ _ ∧ _ ≤ m.acquired at h
  simp only [usLimit,caLimit,equity,Split.size]
  omega

/-- A binding purchase contract is associated only with this purchase.
    At February 29 anniversaries the full-year test below rejects
    ambiguity about what happens on the anniversary itself. -/
def validateLoan (p : Tranche) : Except String Unit := do
  if !p.origin.valid || p.origin.stamp > 20250101 || p.principal = 0 ||
      (p.continuouslySecuredSince19871013 && p.origin.stamp > 19871013) ||
      (p.pre1982PrincipalOrFamilyDwellingAtBorrowing && p.origin.stamp ≥ 19820701) then
    throw "Review 2025 principal, original security, date or pre-July-1982 status"
  if let some c := p.binding then
    if ![c.entered,c.closeBy,c.purchased].all California.Date.valid ||
        c.entered.stamp > c.closeBy.stamp || c.entered.stamp > c.purchased.stamp ||
        c.purchased.stamp > 20250101 || c.purchased.stamp != p.origin.stamp then
      throw "Review the contract for this principal residence and purchase debt"
  if let some r := p.refinancing then
    if ![r.date,r.originalMaturity,r.firstMaturity].all California.Date.valid ||
        r.date.stamp ≤ p.origin.stamp || r.date.stamp > 20250101 ||
        r.originalMaturity.stamp < r.date.stamp || r.firstMaturity.stamp < 20251231 ||
        r.immediatelyBefore = 0 || r.improvements > p.principal-r.immediatelyBefore then
      throw "Review this first refinancing, cash-out proceeds and maturities"
  if trace p 20250101 != trace p 20251231 then
    throw "Split 2025 at expiration of the protected refinancing term"

def qualifies (s : Bool) (l : HomeLoan) :=
  secured l.security && residence l.home && shareHomes s false 1 l.spouseHomes

-- One tranche at one rate. The original pre-July-1982 use exception
-- does not redate a new refinancing for §56(e)(3).
def amtHousing (l : HomeLoan) (m : Split) : Nat :=
  if l.loan.refinancing.isNone && l.loan.origin.stamp < 19820701 &&
      l.loan.pre1982PrincipalOrFamilyDwellingAtBorrowing then m.size
  else if housingUse l.home l.dwelling true false then
    m.legacy + m.modern + if l.loan.tracedAcquisition then m.grandfather else 0
  else 0

structure Money where
  regular : Nat := 0
  minimum : Nat := 0
  deriving DecidableEq, Repr, ToJson

def Money.difference (d : Money) := (d.regular : Int) - d.minimum

structure LoanReport where
  balances : Split
  federalDebt : Nat
  stateDebt : Nat
  housingDebt : Nat
  federal : Money
  california : Money
  insuranceDisallowed : Nat
  deriving DecidableEq, Repr, ToJson

def amount (l : HomeLoan) (limit : Nat) :=
  Mortgage.allowed l.interestPaid l.loan.principal limit +
    Mortgage.allowed l.pointsAllocable l.loan.principal limit

def loanAmounts (s : Bool) (l : HomeLoan) : LoanReport :=
  let m := trace l.loan 20250101
  let eligible := qualifies s l
  let us := if eligible then usLimit s m else 0
  let ca := if eligible then caLimit s m l.valueForEquityLimit else 0
  let housing := amtHousing l m
  let both := fun limit => Money.mk (amount l limit) (amount l (min limit housing))
  ⟨m,us,ca,housing,both us,both ca,l.premiums⟩

def calculateLoan (s : Bool) (l : HomeLoan) : Except String LoanReport := do
  validateLoan l.loan
  if !l.oneFullYearLevelLoanAndNoOtherClaim || !shareHomes s false 1 l.spouseHomes ||
      (l.loan.binding.isSome && l.home != .principal) then
    throw "Need a single full-year level loan, no investment, rental allocation or competing spouse claim"
  if let .second _ letOut own fair := l.home then
    if own+fair > 365 || (!letOut && fair != 0) then
      throw "Review personal use and fair-rent days"
  let r := loanAmounts s l
  let m := r.balances
  if r.housingDebt > 0 && r.housingDebt < m.size &&
      (m.grandfather > 0 && !l.loan.tracedAcquisition ||
       m.acquired > Mortgage.stateAcquisition m.debts s && r.stateDebt < m.size) then
    throw "Review competing equity allocations or a mixed untraced grandfathered balance"
  return r

theorem identical_housing (s : Bool) (l : HomeLoan) (r : LoanReport)
    (h : r = loanAmounts s l) (enough : r.stateDebt ≤ r.housingDebt) :
    r.california.difference = 0 := by
  subst r
  simp only [loanAmounts] at enough ⊢
  rw [Nat.min_eq_left enough]
  simp [Money.difference]

theorem nonqualified (s : Bool) (l : HomeLoan) (n : 0 < l.loan.principal)
    (h : qualifies s l = false) :
    (loanAmounts s l).federal = {} ∧ (loanAmounts s l).california = {} := by
  have z : l.loan.principal / 2 / l.loan.principal = 0 :=
    Nat.div_eq_of_lt (by omega)
  simp [loanAmounts,h,amount,Mortgage.allowed,show ¬ l.loan.principal ≤ 0 by omega,z]

def ftbLoan (pool : Bool) : HomeLoan :=
  { home := .principal, spouseHomes := 0, dwelling := .house, security := .recorded,
    loan := ⟨pool,⟨2024,1,2⟩,false,false,none,none,if pool then 15000 else 12000⟩,
    interestPaid := if pool then 1200 else 950, valueForEquityLimit := 500000,
    pointsAllocable := 0, premiums := 0, oneFullYearLevelLoanAndNoOtherClaim := true }

def refiLoan (protectedTerm : Bool) : HomeLoan :=
  let r := Refinancing.mk ⟨2023,3,1⟩ ⟨if protectedTerm then 2036 else 2024,6,30⟩ true
    ⟨2053,3,1⟩ 900000 100000
  { ftbLoan true with
    loan := ⟨true,⟨2016,6,30⟩,false,false,none,some r,1000000⟩,
    valueForEquityLimit := 1700000, interestPaid := 50000, premiums := 840 }

theorem schedule_p :
    ((calculateLoan false (ftbLoan false)).toOption.map (·.california.difference)) = some 950 ∧
    ((calculateLoan false (ftbLoan true)).toOption.map (·.california.difference)) = some 0 :=
  by decide +kernel

theorem term_changes_tax_base :
    let bases := fun b => (calculateLoan false (refiLoan b)).toOption.map
      (fun r => (r.federal.regular,r.california.regular))
    bases true = some (45000,50000) ∧ bases false = some (37500,50000) := by decide +kernel

end TaxLaw.Interest
