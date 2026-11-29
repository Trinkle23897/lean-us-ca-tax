import TaxLaw.PassiveReturn

namespace TaxLaw.Passive
open Lean

inductive IncomeType where
  | ordinary | portfolioAndExpenses | investmentDisposition | dispositionOfPassiveInterest
  | earned911 | qualifiedHomeInterest | expensesUnder280Ac5
  deriving DecidableEq

def inPool (k : IncomeType) (inOrdinaryCourse fromWorkingCapital : Bool) :=
  match k with
  | .earned911 | .qualifiedHomeInterest | .expensesUnder280Ac5 => false
  | .portfolioAndExpenses | .investmentDisposition => inOrdinaryCourse && !fromWorkingCapital
  | _ => true

def taxableDividends (gross received243or245 : Nat) := gross-received243or245

def significantShares (resultsAfterPrior : List Int) :=
  proRata (resultsAfterPrior.map Int.toNat) resultsAfterPrior.sum.toNat

def nonDepreciableRent (depreciableBasis allUnadjustedBasis netAfterCarry : Nat) :=
  if 10*depreciableBasis < 3*allUnadjustedBasis then netAfterCarry else 0

def equityLending (passiveIncome financedInterest : Nat) := min passiveIncome financedInterest

def maximumMoved (significant nondepreciable lending : Nat) :=
  max significant (max nondepreciable lending)

def developmentRental (dispositionGain firstRentedWithin12Months
    materialOrSignificantEnhancementIncludingReferenceProperty : Bool) :=
  dispositionGain && firstRentedWithin12Months &&
    materialOrSignificantEnhancementIncludingReferenceProperty

def intangibleLicensing (acquiredAfterCreationOrSubstantialWork : Bool)
    (grossRoyalties reasonableExpenses shareAllYears acquiredValue : Nat) :=
  acquiredAfterCreationOrSubstantialWork && 2*reasonableExpenses ≤ grossRoyalties &&
    4*shareAllYears ≤ acquiredValue

def selfRental (development materiallyInOperatingTrade bindingBeforeFeb19_1988 : Bool) (netAmount : Int) :=
  if development || (materiallyInOperatingTrade && !bindingBeforeFeb19_1988) then netAmount.toNat else 0

theorem self_rental_asymmetry (profit : Nat) :
    selfRental false true false profit = profit ∧ selfRental false true false (-(profit:Int)) = 0 := by
  simp [selfRental]

theorem depreciable_boundary (n income : Nat) (pos : 0 < n) :
    nonDepreciableRent (3*n) (10*n) income = 0 ∧
      nonDepreciableRent (3*n-1) (10*n) income = income := by
  simp [nonDepreciableRent]; omega

def corporateLossUsed (close personalService : Bool) (netActive : Int) (passiveExcess : Nat) :=
  if close && !personalService then min netActive.toNat passiveExcess else 0

inductive Credit where
  | research | targetedJobs | clinical | housing | rehabilitation | otherEligibleBOrD | excluded27 | other
  deriving DecidableEq

def listed (state : Bool) : Credit → Bool
  | .research | .targetedJobs | .clinical | .housing => true
  | .rehabilitation | .otherEligibleBOrD => !state
  | _ => false

def ptpExcessToGroup (k : Credit) (attributableTax credit : Nat) :=
  if k = .housing ∨ k = .rehabilitation then credit-attributableTax else 0

/-- Pre-1990 property OR pass-through holding gets the special
    higher phaseout, alongside rehabilitation credits. -/
def housingOlder (firstServiceYear : Nat) (acquiredPassThrough : Option Nat) :=
  firstServiceYear < 1990 || acquiredPassThrough.any (· < 1990)

/-- Eligible amounts only, after determining character, PTP and
    former-passive adjustments. For CA both housing columns go to
    separate review, since §17561(d) removes the dollar limit.
    No conclusion here on final allowance under other credit rules. -/
structure Claims where
  filer : Claimant
  modifiedIncome : Int
  taxable : Nat
  specialLossOnReturn : Nat
  taxOnPassivePart : Nat
  activeRealty : Nat
  olderHousing : Nat
  rehab : Nat
  housing : Nat
  other : Nat
  deriving DecidableEq, Repr, ToJson, FromJson

structure Credits where
  againstPassive : Nat
  ordinaryAllowance : Nat
  higherPhaseAllowance : Nat
  housingAllowance : Nat
  suspended : Nat
  outsideDollarLimit : Nat
  outsideList : Nat
  deriving DecidableEq, Repr, ToJson

def creditTotal (a : Claims) := a.activeRealty+a.olderHousing+a.rehab+a.housing+a.other

def creditAmount (state : Bool) (tax : Nat → Nat) (a : Claims) : Credits :=
  let noLimit := if state then a.housing+a.olderHousing else 0
  let omitted := if state then a.rehab else 0
  let eligible := creditTotal a - noLimit - omitted
  let income := min eligible a.taxOnPassivePart
  let room := fun n => tax a.taxable - tax (a.taxable-(n-a.specialLossOnReturn))
  let activeUse := min (eligible-income) (min a.activeRealty (room (allowance a.filer a.modifiedIncome false)))
  let remain := eligible-income-activeUse
  if state then ⟨income,activeUse,0,0,remain,noLimit,omitted⟩
  else
    let higher := room (allowance a.filer a.modifiedIncome true)
    let rehab := min remain (min (a.olderHousing+a.rehab) (higher-activeUse))
    let housing := min (remain-rehab) (min a.housing (room (headLimit a.filer) - activeUse - rehab))
    ⟨income,activeUse,rehab,housing,remain-rehab-housing,0,0⟩

theorem credit_once (state : Bool) (tax : Nat → Nat) (a : Claims) :
    let r := creditAmount state tax a
    r.againstPassive + r.ordinaryAllowance + r.higherPhaseAllowance +
      r.housingAllowance + r.suspended + r.outsideDollarLimit + r.outsideList = creditTotal a := by
  cases state <;> simp [creditAmount,creditTotal] <;> omega

theorem ca_housing (tax : Nat → Nat) (a : Claims) :
    (creditAmount true tax a).outsideDollarLimit = a.housing+a.olderHousing ∧
      listed true .rehabilitation = false := by simp [creditAmount,listed]

structure CreditTest where
  state : Bool
  fiscalInput : Claims
  singleOrdinaryLiabilityAndInputsConfirmed : Bool
  deriving Repr, ToJson, FromJson

def testCredit (x : CreditTest) : Except String Credits := do
  let a := x.fiscalInput
  let t := fun n : Nat => (if x.state then California.regularTax .single n
                         else TaxCode.Individual.C.line16Tax .single n).toNat
  if !x.singleOrdinaryLiabilityAndInputsConfirmed || a.filer != .ordinary ||
    a.taxOnPassivePart > t a.taxable || a.specialLossOnReturn > allowance .ordinary a.modifiedIncome false then
    throw "Review tax method, passive credits and deduction equivalent"
  return creditAmount x.state t a

def creditsExample (state : Bool) : CreditTest :=
  ⟨state,⟨.ordinary,300000,280000,0,0,0,0,0,20000,0⟩,true⟩

end TaxLaw.Passive
