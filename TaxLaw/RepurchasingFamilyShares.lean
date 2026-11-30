import TaxLaw.ExchangeOrDividend
import TaxLaw.EstateStockRepurchases

namespace TaxLaw.CorporateEarningsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure OwnerExitBook where
  cash : Nat
  basisOfOneLot : Nat
  available316 : Nat
  deriving Repr, FromJson, ToJson
structure RepurchaseAllocation where
  deathExchange : Nat
  otherExchange : Nat
  gain : Nat
  dividend : Nat
  basisForRemainingShares : Nat
  deriving Repr, ToJson, DecidableEq
def allocateRepurchase (book : OwnerExitBook) (death : Nat) (sale : Bool) :=
  let first := min death book.cash
  let rest := if sale then book.cash-first else 0
  let cost := DRD.ratio (first+rest) book.cash book.basisOfOneLot
  RepurchaseAllocation.mk first rest (first+rest-cost) (book.cash-first-rest) (book.basisOfOneLot-cost)
theorem death_exchange_has_priority (book : OwnerExitBook) (a : Nat) (alternative : Bool) :
    let t := allocateRepurchase book a alternative
    t.dividend+t.deathExchange+t.otherExchange = book.cash ∧
      t.deathExchange = min a book.cash := by
  cases alternative <;> simp [allocateRepurchase] <;> omega

-- One gain lot of a resident individual. Earnings cover the whole
-- nonexchange portion. Reassign its basis under Reg. §1.302-2(c)
-- to the proper remaining holder, who may be a family member.
structure CashExitYear where
  status : ShareExit
  estate : Option EstateDistribution
  us : OwnerExitBook
  ca : OwnerExitBook
  period : Taxable.Holding
  wages : Nat
  residentOneDomesticLotProratedBasisAndRemainingHolderVerified : Bool
  deriving Repr, FromJson, ToJson
structure CashExitReturns where
  usStatus : Classification302
  stateStatus : Classification302
  us : RepurchaseAllocation
  ca : RepurchaseAllocation
  qualified : Nat
  owner : InvestorTaxes
  deriving DecidableEq, Repr, ToJson
def deathPartForExit (x : CashExitYear) : Option Nat := do
  let some e := x.estate | return 0
  guard (e.on.stamp == x.status.on.stamp && e.distributed == x.us.cash)
  let t ← estatePayment303 e
  return t.asExchange303
def cashOwnerTaxes (p : Taxable.Holding) (wages : Nat) (u s : RepurchaseAllocation) :
    Option (Nat × InvestorTaxes) := do
  guard (wages ≥ 60000 && p.soldOrHeldThrough.valid2025 && (ISO.afterMonths p.bought 12).valid &&
    p.bought.valid && p.bought.stamp ≤ p.soldOrHeldThrough.stamp)
  let increase := ((s.gain+s.dividend : Nat) : Int)-u.gain-u.dividend
  let longTerm := (ISO.afterMonths p.bought 12).stamp < p.soldOrHeldThrough.stamp
  let f := Payout.ordinaryOwner wages longTerm u.gain increase
  let div : Taxable.Dividend := ⟨⟨true,false,false,false,false,false⟩,p,u.dividend,u.dividend,false,0⟩
  let bill ← (Taxable.dividendReturn ⟨f,div,true⟩).toOption
  return (bill.qualifiedDividend,investorTaxLines bill.owner)
def familyBuybackTaxes (x : CashExitYear) : Option CashExitReturns := do
  guard (x.residentOneDomesticLotProratedBasisAndRemainingHolderVerified &&
    x.status.holder == .individual && x.period.soldOrHeldThrough.stamp == x.status.on.stamp &&
    x.us.cash == x.ca.cash && x.us.cash > 0 && x.us.basisOfOneLot ≤ x.us.cash &&
    x.ca.basisOfOneLot ≤ x.ca.cash)
  let first ← deathPartForExit x
  let uStatus ← classifyExit false false x.status
  let sStatus ← classifyExit false true x.status
  let u := allocateRepurchase x.us first (uStatus.exchanged == uStatus.total)
  let s := allocateRepurchase x.ca first (sStatus.exchanged == sStatus.total)
  guard (u.dividend ≤ x.us.available316 && s.dividend ≤ x.ca.available316)
  let (qualified,taxes) ← cashOwnerTaxes x.period x.wages u s
  return ⟨uStatus,sStatus,u,s,qualified,taxes⟩
def familyBuybackRule (k : String) (q : CashExitYear) : Option (Resolution CashExitReturns) :=
  if ["US:301","US:302","US:303","US:316","US:317","US:318","17321","17322"].contains k then
    (familyBuybackTaxes q).map fun r => .onlyWhen true r r else none
theorem familyBuyback_cases (k : String) (q : CashExitYear) (v : CashExitReturns) :
    resolve (familyBuybackRule k) q = some v ↔ permits (familyBuybackRule k) q v := prescribed_effect _ _ _
def cashFamily (agrees returns estate : Bool) : CashExitYear :=
  let e := {reachesEstate 1 1 with interestReductionIncludingBindingContribution := 45000,distributed := 90000}
  let lot := (Payout.redemptionTest .parent).holding
  ⟨familyExit agrees returns,if estate then some e else none,⟨90000,45000,100000⟩,⟨90000,60000,100000⟩,lot,120000,true⟩
def exitAmounts (x : CashExitYear) :=
  (familyBuybackTaxes x).map fun r => (r.qualified,r.us.basisForRemainingShares,r.owner.federalAGI,r.owner.californiaAGI)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 10000000 in
theorem related_holder_and_estate_change_both_returns :
    exitAmounts (cashFamily true false false) = some (0,0,165000,150000) ∧
    exitAmounts (cashFamily true true false) = some (90000,45000,210000,210000) ∧
    exitAmounts (cashFamily false false true) = some (45000,22500,187500,180000) :=
  by refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
