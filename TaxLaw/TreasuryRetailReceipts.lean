import TaxLaw.StateRetailTaxLayers
import TaxLaw.TransportRevenues

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

def projectFiscal (d : Date) := if d.month ≥ 7 then d.year else d.year - 1
structure LegislatureVote where
  members : Nat
  concurring : Nat
  journalRollCall : Bool
  deriving Repr, ToJson, FromJson
def twoThirdsMembers (v : LegislatureVote) :=
  v.journalRollCall && v.members > 0 && v.concurring ≤ v.members && 2*v.members ≤ 3*v.concurring
structure TreasuryLoan where
  authorized16310and16381 : Bool
  obstructsFundPurpose : Bool
  principal : Nat
  rateForPeriodPPM : Nat
  deriving Repr, ToJson, FromJson
def treasuryLoanRows (investment : Bool) (x : TreasuryLoan) :=
  let ok := x.authorized16310and16381 && !(investment && x.obstructsFundPurpose)
  regionalRow ok (if investment then "Cashflow loan exempt from §16310(b)(2). Repay with interest at Board-determined fund earnings rate."
    else "General Fund borrowing permitted. Repay with pooled money interest.") ++
    measured ok ((x.principal : Rat) * (1000000+x.rateForPeriodPPM) / 1000000)

-- Cumulative targets allow short quarters to catch up, without advancing
-- next quarter's share. Quarter numbers start in July.
def fixedMassTarget (y q : Nat) :=
  if y == 2007 then q*15549183700 else min q 3*30873500000+(q-3)*11502900000
def massCatchup (target paid incoming : Nat) := min incoming (target-paid)
theorem mass_transfer_fills_shortfall (due paid cash : Nat) (h : paid ≤ due) :
    paid + massCatchup due paid cash = min due (paid+cash) := by unfold massCatchup; omega
def earlyPublicTarget (y revenue : Nat) : Rat :=
  let base := if y == 2001 then 8100000000 else 3700000000
  if y == 2001 || y == 2002 then (min base revenue : Nat) + ((revenue-base : Nat) : Rat)/2
  else if y == 2003 then (revenue-8745000000 : Nat)
  else if y == 2004 || y == 2005 then 0 else revenue
structure FuelSpill where
  totalTransit : Rat
  mass : Rat
  deferred : Nat
  relief : Nat
  toll : Nat
  dedicatedBudget : Nat
  deriving Repr, DecidableEq
def trancheAdded (low cap prev add : Nat) :=
  min cap (prev+add-low) - min cap (prev-low)
def spillAllocation (y q prev add alreadyMass : Nat) : FuelSpill :=
  if y < 2006 then
    ⟨earlyPublicTarget y (prev+add)-earlyPublicTarget y prev,0,0,
      if y == 2004 then trancheAdded 0 14000000000 prev add else 0,0,0⟩
  else if y == 2006 then
    let deferred := trancheAdded 0 20000000000 prev add
    let toll := trancheAdded 20000000000 12500000000 prev add
    ⟨(add-deferred-toll : Nat),0,deferred,0,toll,trancheAdded 32500000000 3300000000 prev add⟩
  else
    let mass : Rat := if y < 2009 then massCatchup (fixedMassTarget y q) alreadyMass add
      else if TraderRights.transportAll y then add else (add : Rat)/2
    ⟨(add : Rat)-mass,mass,0,0,0,0⟩
structure DedicatedRetail where
  duringJuly2011ThroughJune2016 : Nat
  otherNetRevenue : Nat
  actuallyAllocatedForProtectedSales : Nat
  financeFindsOverpayment : Bool
  deriving Repr, ToJson, FromJson
def allocationFrozen (p : DedicatedRetail) :=
  p.financeFindsOverpayment && p.actuallyAllocatedForProtectedSales > p.duringJuly2011ThroughJune2016
def bookedLocal (p : DedicatedRetail) := p.otherNetRevenue +
  if allocationFrozen p then p.actuallyAllocatedForProtectedSales else p.duringJuly2011ThroughJune2016
structure RetailFundQuarter where
  day : Date
  transactionsCalendarYear : Nat
  boardAndDepartmentEstimateWithFinanceConcurrence : Bool
  controllerOrder : Bool
  fundGrossIncludingAllDisbursements : Nat
  refundsPart1CreditsOrRefunds60202AndCivil1793_25 : Nat
  netAt475 : Nat
  netAt5ExcludingMotorFuel : Nat
  spillInEarlierQuarters : Nat
  massTransferredEarlier : Nat
  motorLicenseIncreaseNetSince1990 : Nat
  useAndDieselAt475Net : Nat
  localRevenue : DedicatedRetail
  publicSafety : DedicatedRetail
  loan : TreasuryLoan
  assembly : LegislatureVote
  senate : LegislatureVote
  proposedStatuteConsistentAndFurthersPurposes : Bool
  deriving Repr, ToJson, FromJson
def retailTreasuryRows (src : String) (p : RetailFundQuarter) : Plan RegionalEffect :=
  let y := projectFiscal p.day
  let q := quarterNumber p.day - (4*y+1)
  let excess := p.netAt475-p.netAt5ExcludingMotorFuel
  let x := spillAllocation y q p.spillInEarlierQuarters excess p.massTransferredEarlier
  let rem := x.totalTransit-x.dedicatedBudget
  let paid := p.refundsPart1CreditsOrRefunds60202AndCivil1793_25
  let locals := bookedLocal p.localRevenue
  let safety := bookedLocal p.publicSafety
  let balance := (p.fundGrossIncludingAllDisbursements : Rat)-paid-x.mass-x.totalTransit-
    (x.deferred+x.relief+x.toll+p.motorLicenseIncreaseNetSince1990+p.useAndDieselAt475Net+locals+safety)
  let estimated := p.day.valid && y == p.transactionsCalendarYear && p.boardAndDepartmentEstimateWithFinanceConcurrence
  let ok := estimated && p.controllerOrder && balance ≥ 0 &&
    (q > 1 || p.spillInEarlierQuarters == 0) &&
    (y < 2007 || y > 2008 || p.massTransferredEarlier ≤ min p.spillInEarlierQuarters (fixedMassTarget y (q-1)))
  let amount := fun yr => measured (ok && y == yr) x.totalTransit
  let special := ok && y == 2006
  let catchup := fun yr => measured (ok && y == yr) x.mass ++
    seek (ok && y == yr && q == 4 && x.mass + p.massTransferredEarlier < (fixedMassTarget yr 4 : Rat))
      "Year-end receipts fell short of the Mass Transportation target."
  ⟨src, [regionalAmount ok paid ++ seek (!ok) "Check Controller order, year, estimates and quarterly balances.",
    regionalRow ok "Excess over hypothetical 5% with exempt motor fuel. Transfer Public Transportation share." ++
      regionalAmount ok excess ++ measured ok x.totalTransit,
    amount 2001,amount 2002,amount 2003,
    regionalAmount (ok && y == 2004) x.relief ++ seek (ok && y == 2004 && q == 4 &&
      p.spillInEarlierQuarters + excess < 14000000000) "Verify funding of $140M Traffic Congestion Relief repayment.",
    amount 2005,regionalRow special "Distribute in statutory order.",
    regionalAmount special x.deferred,regionalAmount special x.toll,regionalAmount special x.dedicatedBudget,
    measured special rem,measured special (rem/5),measured special (rem*2/5),measured special (rem*2/5),
    catchup 2007,catchup 2008 ++ measured (ok && y > 2012) x.mass,measured (ok && TraderRights.transportAll y) x.mass,
    regionalAmount ok p.motorLicenseIncreaseNetSince1990,regionalAmount ok p.useAndDieselAt475Net,
    regionalAmount ok locals,regionalRow (allocationFrozen p.localRevenue) "Local Revenue credited. No period adjustment.",
    regionalAmount ok safety,regionalRow (allocationFrozen p.publicSafety) "Public Safety credited. No period adjustment.",
    regionalRow ok "General Fund balance." ++ measured ok balance,
    regionalRow estimated "Quarterly transfer. Estimates use the calendar year in which the fiscal year starts.",
    treasuryLoanRows false p.loan,
    regionalRow (twoThirdsMembers p.assembly && twoThirdsMembers p.senate && p.proposedStatuteConsistentAndFurthersPurposes)
      "Legislature may amend."]⟩
def treasuryQuarter : RetailFundQuarter :=
  ⟨⟨2008,12,31⟩,2008,true,true,80000000000,250000000,60000000000,20000000000,28000000000,28000000000,
    30000000,60000000,⟨0,40000000,0,false⟩,⟨0,70000000,0,false⟩,⟨true,false,5000,10000⟩,⟨80,54,true⟩,⟨40,27,true⟩,true⟩

structure LostDiesel where
  transferDay : Date
  counterfactualDieselSalesByDate : List (Date × Nat)
  refundsAnd2011Deposit : Nat
  concurrenceOfFinance : Bool
  deriving Repr, ToJson, FromJson
def dieselBaseLost (p : LostDiesel) :=
  ((p.counterfactualDieselSalesByDate.filter fun d => withinProgram ⟨2022,10,1⟩ ⟨2023,9,30⟩ d.1).map Prod.snd).sum
def savedDieselTransfer (p : LostDiesel) : Option Rat := do
  let part1 := (dieselBaseLost p : Rat)*19/400
  guard (withinProgram ⟨2023,4,1⟩ ⟨2024,3,31⟩ p.transferDay && p.concurrenceOfFinance &&
    p.counterfactualDieselSalesByDate.all (·.1.valid) && (p.refundsAnd2011Deposit : Rat) ≤ part1)
  return part1-p.refundsAnd2011Deposit
def lostDieselRows (src : String) (p : LostDiesel) : Plan RegionalEffect :=
  let result := savedDieselTransfer p
  ⟨src,[regionalRow result.isSome "Quarterly estimate absent §6357.4 net of refunds and Local Revenue Fund 2011 share.",
    measured result.isSome (result.getD 0) ++ regionalRow result.isSome "Controller transfers from Retail Sales Tax to Public Transportation.",
    regionalAmount result.isSome (dieselBaseLost p)]⟩
def dieselEstimate : LostDiesel :=
  ⟨⟨2024,3,31⟩,[(⟨2023,9,30⟩,4000000),(⟨2023,10,1⟩,8000000)],42500,true⟩
theorem fiscal_targets_and_diesel_window :
    (spillAllocation 2008 2 28000000000 40000000000 28000000000).mass = 33747000000 ∧
    spillAllocation 2006 2 19000000000 16000000000 0 = ⟨2500000000,0,1000000000,0,12500000000,2500000000⟩ ∧
    savedDieselTransfer dieselEstimate = some 147500 ∧
    savedDieselTransfer {dieselEstimate with transferDay := ⟨2024,4,1⟩} = none := by decide +kernel
end TaxLaw.StateProcedureLaw
