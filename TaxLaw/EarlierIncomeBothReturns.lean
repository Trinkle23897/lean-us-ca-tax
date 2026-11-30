import TaxLaw.LimitationWhenDistributed
import TaxLaw.ForeignOwner
import TaxLaw.CompanyAndInvestorAmounts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
structure SoleForeignInvestor where
  wages : Personal.Input
  income : Overseas.Subpart
  tested : Overseas.Tested
  opening : Overseas.Pools
  cash : Nat
  caOpening : Nat
  caEarnings : Nat
  usBasis : Nat
  caBasis : Nat
  investments : InvestmentYear
  elected8960 : Bool
  soleOwnerBothEPOrdinaryDividendNo962NoFX : Bool
  deriving Repr, FromJson, ToJson
structure PriorIncomeReturn where
  subpart : Overseas.InclusionAccount
  gilti : Nat
  distributions : OrderedCycle
  closingCA : Nat
  closingUSStock : Nat
  closingCAStock : Nat
  niitDifference : Int
  taxes : InvestorTaxes
  deriving Repr, DecidableEq, ToJson
def bothOnControlled (q : SoleForeignInvestor) : Option PriorIncomeReturn := do
  let i := q.investments
  guard (investmentValid i && i.ownershipShare.owned == i.ownershipShare.total &&
    i.firstCFCDate.stamp ≤ 20250101 && i.lastCFCDate.stamp == 20251231 &&
    i.daysControlled == 365 && i.yearDays == 365 && i.earningsPriorPositive == q.opening.total &&
    i.currentEarnings == (q.income.ep.earnings:Int) && i.distributionsForYear == q.cash)
  let facts : Overseas.SoleOwner :=
    ⟨q.wages,q.soleOwnerBothEPOrdinaryDividendNo962NoFX,q.income,q.tested,q.opening,
      q.caOpening,q.caEarnings,q.usBasis,q.caBasis,q.cash,shareholderQuarters i,q.elected8960⟩
  let r ← (Overseas.controlledTax facts).toOption
  let income := r.subpart.current+r.subpart.restored+r.gilti
  let available : Overseas.Pools :=
    ⟨q.opening.first,q.opening.second+income,q.opening.normal+(q.income.ep.earnings-income)⟩
  let cycle ← distributeBeforeInvestment
    {investment := i,currentAndOpening := available,firstBefore1996ExcessPassive := 0,cash := q.cash,
     dollarsInOneGroupOrderingAndNoExtraAdjustmentsVerified := q.soleOwnerBothEPOrdinaryDividendNo962NoFX}
  guard (cycle.actual == r.flow)
  return ⟨r.subpart,r.gilti,cycle,r.closingCAEP,r.costUS,r.costCA,r.change8960,investorTaxLines r.owner⟩
def priorIncomeRule (k : String) (q : SoleForeignInvestor) : Option (Resolution PriorIncomeReturn) :=
  if ["US:951","US:951A","US:952","US:954","US:956","US:959","US:961","17024.5"].contains k then
    (bothOnControlled q).map (fun v => .onlyWhen true v v) else none
theorem priorIncome_cases (k : String) (q : SoleForeignInvestor) (v : PriorIncomeReturn) :
    resolve (priorIncomeRule k) q = some v ↔ permits (priorIncomeRule k) q v :=
  prescribed_effect _ _ _
def heldAtFourQuarters (related elect : Bool) : SoleForeignInvestor :=
  let p := Overseas.closeCompany 60000
  ⟨p.person,p.usEP,p.testedAfterExclusions,p.openingUS,p.cashDividendOrdinary,p.openingCAAvailable,
    p.yearCAEP,p.costUS,p.costCA,securedCFC related,elect,true⟩
def heldIncome (related elect : Bool) :=
  (bothOnControlled (heldAtFourQuarters related elect)).map (fun r =>
    (r.distributions.actual.new951BAmount,r.closingUSStock,r.closingCAStock,r.niitDifference,r.taxes.federalAGI,r.taxes.californiaAGI))
set_option maxRecDepth 100000 in
theorem investment_on_resident_returns :
    heldIncome true false = some (30000,180000,140000,-40000,290000,250000) ∧
    heldIncome false false = some (0,150000,140000,-10000,260000,250000) ∧
    heldIncome true true = some (30000,180000,140000,0,290000,250000) :=
  by refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
