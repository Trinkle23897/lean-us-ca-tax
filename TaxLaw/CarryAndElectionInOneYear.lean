import TaxLaw.CaliforniaTaxOrder
import TaxLaw.CaliforniaDeferredClaims
import TaxLaw.CaliforniaLossFreezes
import TaxLaw.CompanyChecks

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open ConstructionLaw (Aggregate PaidAfter Election3870 payout checkGroup election)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- Standalone ordinary 2025 C corporation. A single surviving
    §23609 carry after origin, ownership and entity limits. Other
    computation, assignment and credit-order issues are external. -/
structure LossAndCreditOwner where
  company : Corp.Corporation2025
  ordinaryCALossOrigin : Nat
  researchCarryAvailable : Nat
  separateUnitLossAndCreditLimitsVerified : Bool
  electOnOriginalReturn : Bool
  futureCalendarYear : Nat
  remainingTaxThatYear : Nat
  otherBalancesThatYear : Nat
  deriving Repr, FromJson, ToJson

structure CarryAndPayment where
  taxes : CompanyTaxes
  ordinarySuspensionAndExtension : Nat × Nat
  currentCredit : Nat
  ordinaryCreditCarry : Nat
  electedDollars : Nat
  laterAnnualUse : Option ConstructionLaw.PaidCents
  deriving DecidableEq, Repr, ToJson

def isolatedCarries (x : LossAndCreditOwner) :=
  let s := x.company.state
  x.separateUnitLossAndCreditLimitsVerified && 2008 ≤ x.ordinaryCALossOrigin &&
    x.ordinaryCALossOrigin < 2025 && x.futureCalendarYear ≥ 2025 &&
    !s.bankOrFinancial && s.businessBelowTMT + s.businessAboveTMT + s.priorMinimumCredit +
      s.lowIncomeHousingCredit + s.unusedSpecialCreditAgainstAMT + s.eligibleDisaster == 0

def companyWithCreditElection (x : LossAndCreditOwner) : Option CarryAndPayment := do
  guard (isolatedCarries x)
  let available := x.researchCarryAvailable
  let s := {x.company.state with businessBelowTMT := available}
  let return25 ← (Corp.calculate {x.company with state := s}).toOption
  guard (!return25.protectedTrade && return25.classification != .exempt)
  let c := return25.california
  let before := c.regular.toNat
  let research : Conform.Credit := ⟨"23609",false,false,true,false⟩
  let otherwise := Conform.usable true
    ⟨research,available,before,(c.regular-c.tmt).toNat,c.minimum.toNat,none⟩
  let unit : Aggregate :=
    ⟨⟨2025,false,0,[⟨before,available,otherwise⟩],0,true⟩,.noWaiverInAnnualBudget⟩
  let g ← checkGroup .chapter42 unit
  guard (c.credits == (g.current : Int))
  let net := return25.caBeforeLoss
  let loss := min net.toNat s.ordinaryNOL
  let paused := CarryLaw.stay .recent true
    ⟨2025,x.ordinaryCALossOrigin,⟨0,0,0,0,net,[net]⟩,loss,false,false,false,none⟩
  guard (c.taxable.toNat + (loss-paused.1) == net.toNat)
  let claim : Election3870 := ⟨unit,[⟨1,.cCorporation,available,0,0,g.solelyBecauseOfCap,true⟩],
    x.electOnOriginalReturn,x.separateUnitLossAndCreditLimitsVerified⟩
  let pool ← if x.electOnOriginalReturn then election false true claim else some 0
  let next : PaidAfter := ⟨claim,1,x.futureCalendarYear-2025,⟨x.futureCalendarYear,1,1⟩,
    x.remainingTaxThatYear,x.otherBalancesThatYear,true⟩
  return ⟨companyTaxLines return25,paused,g.current,available-g.current-pool,pool,payout false true next⟩

def jointStateCarryRule (k : String) (x : LossAndCreditOwner) : Option (Resolution CarryAndPayment) :=
  if ["23036","23036.4","23036.5","24416.24","23151","US:11","US:172"].contains k
    then (companyWithCreditElection x).map (fun r => .onlyWhen true r r) else none
theorem jointStateCarry_cases (k : String) (x : LossAndCreditOwner) (r : CarryAndPayment) :
    resolve (jointStateCarryRule k) x = some r ↔ permits (jointStateCarryRule k) x r :=
  prescribed_effect _ _ _

def deductionAndDeferral (elect : Bool) : LossAndCreditOwner :=
  let us := {Cases.regularUS with adjustedFinancialIncome := 76000000, losses := [⟨2023,300000⟩]}
  let state := {Cases.company.state with ordinaryNOL := 300000, eligibleAMTNOL := 300000}
  let corp := {Cases.company with operatingProfit := 76000000, us, state}
  ⟨corp,2023,9000000,true,elect,2028,130000,20000⟩

def operatingAndElection (elect : Bool) :=
  (companyWithCreditElection (deductionAndDeferral elect)).map fun x =>
    (x.taxes.californiaTax,x.taxes.federalTax,x.ordinarySuspensionAndExtension,
      x.ordinaryCreditCarry,x.electedDollars,x.laterAnnualUse.map (·.cash))

set_option maxRecDepth 100000 in
theorem conversion_reaches_only_cap_denials :
    operatingAndElection true = some (1718400,15536136,(300000,3),2282400,1717600,some 19352000) ∧
    operatingAndElection false = some (1718400,15536136,(300000,3),4000000,0,none) :=
  by constructor <;> rfl
end TaxLaw.CorporateEarningsLaw
