import TaxLaw.FiduciaryPropertyAndDNI

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open TrustIncome

/-- Form 1041 ordinary and 0/15/20 percent preferential rates. The
    separately taxed ESBT S portion uses the top ordinary rate. -/
def fiduciaryRates (year : Nat) (s : Bool) (ti prefer : Nat) : Option Nat :=
  if year==2025 then some (regular s ti prefer) else if year != 2026 then none else
    let ordinary := fun v => if s then 37*v else 10*v+14*(v-3300)+11*(v-11700)+2*(v-16000)
    let low := ti-prefer
    let capital := 15*(ti-max low 3300)+5*(ti-max low 16250)
    some ((min (ordinary ti) (ordinary low+capital)+50)/100)

structure STrustPortion where
  elected1361 : Bool := false
  passThrough1366AfterCapitalLimits : Int := 0
  stockDispositionsAfterCapitalLimits : Int := 0
  preferentialIncluded : Nat := 0
  incomeTaxAndAdministrationAllocated : Nat := 0
  debtInterestForShares : Nat := 0
  otherwiseUnnecessaryAdministrativeCosts : Nat := 0
  ceasesThisYearCarryToEntireTrust : Option Nat := none
  deriving Repr, ToJson, FromJson

def STrustPortion.base (x : STrustPortion) :=
  (x.passThrough1366AfterCapitalLimits+x.stockDispositionsAfterCapitalLimits-
    x.incomeTaxAndAdministrationAllocated-x.debtInterestForShares).toNat

structure EstateReturn where
  ledger : EstateLedger
  esbt : STrustPortion := {}
  specificClassAllocation : Bool := false
  -- The gross DNI used for tier one can require restoration of
  -- charitable allocations against modifications under §643(a)(7).
  restoreToDNIWithoutCharity : Nat := 0
  deriving Repr, ToJson, FromJson

namespace EstateReturn
def distributed (x : EstateReturn) := pass x.ledger.book
def ordinaryBase (x : EstateReturn) : Option Nat := do
  guard (separate x.ledger.trust.kind)
  let ex ← x.ledger.trust.exemption
  return (x.ledger.net-x.distributed.taxableK1-ex).toNat

def tax (x : EstateReturn) := x.ordinaryBase.bind fun b =>
  fiduciaryRates x.ledger.trust.year false b x.ledger.preferentialAfterAllocation
def sTax (x : EstateReturn) :=
  if x.esbt.elected1361 then fiduciaryRates x.ledger.trust.year true x.esbt.base x.esbt.preferentialIncluded else none

def rows641 (x : EstateReturn) : List EstimateLine :=
  let a := x.ledger
  let b := x.esbt
  let yes := b.elected1361
  let t := metTest
  let s := baseLine yes
  [knownDollars x.tax,t (a.dni>a.current+a.later),baseLine (a.current>0) a.current,
   t a.trust.estate,baseLine (a.later>0) a.later,knownDollars x.ordinaryBase,
   t yes,s b.base,knownDollars x.sTax,t yes,rateAtRow yes 37 100,s 0,s b.base,
   signedLine yes b.passThrough1366AfterCapitalLimits,signedLine yes b.stockDispositionsAfterCapitalLimits,
   s b.incomeTaxAndAdministrationAllocated,s b.debtInterestForShares,s 0,s 0,s 0,
   s b.otherwiseUnnecessaryAdministrativeCosts,t yes,knownDollars (if yes then x.tax else none),
   s a.dni,taxLine yes "Separate S items are excluded from regular trust tax and DNI.",
   knownDollars b.ceasesThisYearCarryToEntireTrust,t yes]

def simpleReturn (x : EstateReturn) := x.ledger.ordinaryTrust
def complexReturn (x : EstateReturn) := separate x.ledger.trust.kind && !x.simpleReturn
def firstCap (x : EstateReturn) :=
  let a := x.ledger
  let i := a.modified
  min a.current (disposable
    {i with beforeDistributionAndExemption:=i.beforeDistributionAndExemption+
            (if x.simpleReturn then 0 else a.trust.charitableExpense+x.restoreToDNIWithoutCharity)})
def secondCap (x : EstateReturn) := min x.ledger.later (x.ledger.dni-x.ledger.current)
def first (x : EstateReturn) (b : DistributionShare) :=
  (x.firstCap*b.requiredIncome,max 1 x.ledger.current)
def second (x : EstateReturn) (b : DistributionShare) :=
  (x.secondCap*x.ledger.distribute b,max 1 x.ledger.later)

def tranche (x : EstateReturn) (b : Bool) (part : DistributionShare → Nat × Nat) :=
  let s := x.ledger.selectedShare.map part
  fractionAtRow (b && s.isSome) (s.getD (0,1))
def taxableAllocation (x : EstateReturn) (b : Bool) :=
  let a := x.ledger
  let useRatio := !x.specificClassAllocation && a.trust.charitableExpense==0
  let share := fun p =>
    let (n,d) := x.first p
    let (k,r) := x.second p
    ((n*r+k*d)*(a.dni-a.exemptInterestAfterExpensesAndCharitableShare),d*r*max 1 a.dni)
  x.tranche (b && useRatio) share ++
    missingEstimate (b && !useRatio) "Preserve each income class and verify the instrument's allocation and charitable share."
def closingYear (x : EstateReturn) (b : Bool) :=
  numbers (b && x.ledger.selectedShare.isSome) ((x.ledger.selectedShare.map (·.applicableBeneficiaryYear)).getD 0)

def rows651 (x : EstateReturn) :=
  let a := x.ledger
  [metTest x.simpleReturn,metTest (required a.trust.kind), metTest (!a.book.eligibleCharityTerms),
   baseLine x.simpleReturn x.distributed.taxableK1,baseLine x.simpleReturn (a.dni-a.book.exemptInDNI)]
def rows652 (x : EstateReturn) :=
  [x.tranche x.simpleReturn x.first,x.taxableAllocation x.simpleReturn,x.closingYear x.simpleReturn]
def rows661 (x : EstateReturn) :=
  let on := x.complexReturn
  let a := x.ledger
  [baseLine on x.distributed.taxableK1,baseLine on a.current,baseLine on a.later,
   baseLine on a.dni,x.taxableAllocation on,baseLine on x.distributed.exemptShare]
def rows662 (x : EstateReturn) :=
  let a := x.ledger
  let on := x.complexReturn
  let over := on && a.current+a.later>a.dni
  [x.taxableAllocation on,x.tranche on x.first,x.tranche on x.second,
   baseLine over a.current,baseLine over a.later,x.tranche over x.second,
   taxLine on "Retain each class under the instrument or proportional DNI allocation.",x.closingYear on]
end EstateReturn

def taxableToFamily (allCurrent : Bool) : EstateReturn :=
  let s : DistributionShare := {requiredIncome:=if allCurrent then 7500 else 5000,
                                 otherCashEligible:=if allCurrent then 0 else 2000}
  let u := {s with otherCashEligible:=if allCurrent then 0 else 8000}
  let t : Estate642 := {kind:= .trust allCurrent false}
  { ledger:={trust:=t,netBefore642AndDistribution:=42000,preferentialAfterAllocation:=30000,
             capitalGainRetainedInPrincipal:=30000,exemptInterestAfterExpensesAndCharitableShare:=3000,
             accountingIncome:=15000,regularShares:=[s,u]} }

theorem estate_income_preserves_dni_priority :
    let a := taxableToFamily false
    a.ledger.dni=15000 ∧ a.firstCap=10000 ∧ a.secondCap=5000 ∧ a.distributed.taxableK1=12000 ∧
    a.ordinaryBase=some 29900 ∧ (taxableToFamily true).ordinaryBase=some 29700 ∧
    fiduciaryRates 2026 false 16000 0=some 3851 ∧ fiduciaryRates 2026 true 16000 0=some 5920 :=
  by decide +kernel

theorem total_carry_and_excess (x : EstateReturn) :
    x.distributed.taxableK1+x.distributed.exemptShare+x.distributed.notCarriedByDNI=
      x.ledger.current+x.ledger.later := by
  simp only [EstateReturn.distributed, EstateLedger.book, pass]
  omega

end TaxLaw.IncomeDeductionsLaw
