import TaxLaw.FundMarketElections

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open Markets (Entry)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure QefResident where
  account : QefParticipation
  election1411 : Bool
  electDelay : Bool
  distributedCurrentLong : Nat
  earlier : List QefAccumulation
  due : Date
  deriving Repr, ToJson, FromJson

inductive ResidentFundHolding where
  | qef (a : QefResident)
  | defaultLot (transaction : ExcessTransaction) (stateBasis : Nat) (long : Bool)
  | marking (term : MarkedElection) (firstYear : Option ExcessTransaction)
  deriving Repr, ToJson, FromJson

structure HolderPortfolio where
  resident : Personal.Input
  company : FundClassification
  position : ResidentFundHolding
  -- One directly held block, same AMT treatment, dividends ordinary,
  -- matching NIIT basis and no other credits, fees or transactions.
  reconciledFormsAndElectionHistory : Bool
  deriving Repr, ToJson, FromJson

structure PortfolioTax where
  annual : TaxedPositions
  closingUS : Option Nat
  closingState : Option Nat
  section1296Basis : Option Nat
  unreversed : Nat
  additionalRegular : Nat
  interestCents : Nat
  postponed : Nat
  releases : List QRelease
  defaultCharge : Option FundAssessment
  combinedCurrentlyDue : Int
  deriving Repr, DecidableEq, ToJson

def taxWithPfic (r : TaxedPositions) (increase interest extension : Nat) : Int :=
  r.jointNet+increase+((interest+50)/100 : Nat)-extension

/-- California RTC §18181 excludes Part VI. California keeps a
    separate basis for sales and includes its own actual dividends. -/
def addDefaultCharge (p : Personal.Input) (x : ExcessTransaction) (caBasis : Nat) (lt : Bool) :
    Option PortfolioTax := do
  let kind := x.event
  let sold := kind == .sale
  let cash := kind == .cash
  let first := kind == .firstMark
  guard ((sold || cash || first) && x.creditable901Withholding == 0 &&
    (!sold || x.valueOrProceedsOr1014 ≥ x.basis) && !x.gainDividend1248)
  let a ← assessPFIC x
  let rest := if cash then currentDividend x-a.excess else 0
  let base := p.base.household
  let restPaid := {p with base := {p.base with household :=
    {base with ordinaryDividends := base.ordinaryDividends+rest}}}
  let usa : Entry := {ordinary := (a.currentOrdinary+a.beforeOrdinary : Nat)}
  let ca : Entry := if sold then Markets.categorized lt ((x.valueOrProceedsOr1014 : Int)-caBasis)
    else if cash then {ordinary := a.excess} else {}
  let full := Markets.dual {usa with ordinary := usa.ordinary+rest} {ca with ordinary := ca.ordinary+rest}
  let t ← (Markets.withBooks restPaid (Markets.dual usa ca) a.excess (chargedPrior a)).toOption
  let marked := if first then a.excess else 0
  let usBasis := x.basis+marked
  let ret := positionReturn full t
  return ⟨ret,if sold then none else some usBasis,if sold then none else some caBasis,
    if first then some usBasis else none,marked,billedTax a,billedInterest a,0,[],some a,
    taxWithPfic ret (billedTax a) (billedInterest a) 0⟩

def addQefCharge (p : Personal.Input) (h : Markets.FundHistory) (x : QefResident) :
    Option PortfolioTax := do
  guard (!x.account.indirect && !x.account.cfcUsShareholder && !x.account.domesticCompanyFormer902 &&
    x.account.treatedLoanFromIncluded == 0)
  let b ← calculateQefEarnings x.account
  let allPaid := Markets.ptQ b
  let current := min allPaid b.attributableEP
  let paidLong := x.distributedCurrentLong
  guard (paidLong ≤ current && paidLong ≤ b.attributableNetCapital &&
    current-paidLong ≤ b.attributableEP-b.attributableNetCapital)
  let t ← (Markets.annualQ ⟨p,h,x.account.election,b,x.election1411,false,true⟩).toOption
  let ret := positionReturn t.inclusions t.owner
  let other := Markets.dual (Markets.netQ {b with attributableEP := current,attributableNetCapital := paidLong})
    t.inclusions.california
  let adjusted := if x.election1411 then (0 : Int) else (allPaid : Int)-current
  let distributed ← (Markets.withBooks p other (other.federal.ordinary+adjusted) adjusted).toOption
  let us := t.owner.federal.line
  guard (!x.electDelay || distributed.federal.line.refundableCredits == us.refundableCredits)
  let election : QefExtensions :=
    ⟨b.attributableEP,allPaid,0,0,x.electDelay,false,us.incomeTaxAfterCredits.toNat,
     distributed.federal.line.incomeTaxAfterCredits.toNat,x.earlier,false,false,false,false,x.due,true⟩
  let old ← releaseTaxes election
  let due := (old.map (·.taxDue)).sum
  let interest := (old.map (·.interestCents)).sum
  let delay := amountDeferredQ election
  return ⟨ret,some t.basisUS,some t.basisCA,none,0,due,interest,delay,old,none,
    taxWithPfic ret due interest delay⟩

def addFundMark (p : Personal.Input) (x : MarkedElection) (first : Option ExcessTransaction) :
    Option PortfolioTax := do
  guard (effectiveMark x && !x.ric && !x.ownerCFC && x.foreignFlowThroughBP.isEmpty)
  if defaultChargeMark x then
    let t ← first
    let start := initialForeignMark x
    guard (t.event == (if x.soldByActualOwner then .sale else .firstMark) &&
      t.valueOrProceedsOr1014 == x.value && t.basis == start.federalBasis &&
      t.basis == startingSaleBasis x && t.firstMarkAfterNonQef && t.currentMarking && start.unreversed == 0)
    return ← addDefaultCharge p t x.openingCalifornia x.longTerm
  guard first.isNone
  let b ← annualMark x
  let y := b.report
  let ret ← passivePositions p (Markets.dual y.us y.ca)
  return ⟨ret,b.saleBasisClosing,y.closing.map (·.stateBasis),y.closing.map (·.federalBasis),
    (y.closing.map (·.unreversed)).getD 0,0,0,0,[],none,ret.jointNet⟩

def portfolioFundReturn (x : HolderPortfolio) : Option PortfolioTax := do
  let s := x.company
  let h ← assembleForeignHistory s
  guard (s.usOwner && s.chain.isEmpty && !s.pooledFund && !s.pledgedWithoutException &&
    s.included951a1b == 0 && !h.current.controlled && Markets.fundNow h == some true &&
    x.reconciledFormsAndElectionHistory)
  match x.position with
  | .qef y => addQefCharge x.resident h y
  | .defaultLot y state lt => do
    guard (!y.currentMarking && (y.event == .sale || y.event == .cash))
    addDefaultCharge x.resident y state lt
  | .marking y first => addFundMark x.resident y first

def fundReturnsRule (k : String) (x : HolderPortfolio) : Option (Resolution PortfolioTax) := do
  let eligible := match x.position with
    | .defaultLot _ _ _ => ["US:1291"]
    | .qef _ => ["US:1293","US:1294","US:1295"]
    | .marking y _ => if defaultChargeMark y then ["US:1291","US:1296"] else ["US:1296"]
  guard (k == "US:1297" || k == "US:1298" || eligible.contains k)
  let v ← portfolioFundReturn x
  return .onlyWhen true v v

theorem fundReturns_exact (k : String) (x : HolderPortfolio) (v : PortfolioTax) :
    resolve (fundReturnsRule k) x = some v ↔ permits (fundReturnsRule k) x v :=
  prescribed_effect _ _ _

def delayedMark : HolderPortfolio :=
  let transaction := chargeLot .firstMark
  let m : MarkedElection :=
    {place := .national,ownerUSorCFC := true,testedPfic := true,effective := true,
     openingForSale := 100000,openingCalifornia := 100000,firstAfterStart := true,
     soldByActualOwner := false,longTerm := true,value := 173100,confirmedAttributedLotAndDates := true}
  ⟨Markets.pay 192000,ownershipPfic 2499,.marking m (some transaction),true⟩

def semiPaidQef : HolderPortfolio :=
  let earnings := {annualShareExample with provenPreviouslyIncluded := 8000}
  let terms : QefResident := ⟨earnings,false,true,2000,[],⟨2026,4,15⟩⟩
  ⟨Markets.pay 195000,ownershipPfic 2499,.qef terms,true⟩

def residentGain : HolderPortfolio :=
  ⟨Markets.pay 192000,ownershipPfic 2499,.defaultLot (chargeLot .sale) 100000 true,true⟩

def newResidentSale : HolderPortfolio :=
  ⟨Markets.pay 192000,ownershipPfic 2499,.marking (entryBasisCase true) none,true⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

theorem first_mark_uses_default_days :
    (portfolioFundReturn delayedMark).map (fun y =>
      (y.annual.recognized.federal.net,y.annual.recognized.california.net,y.additionalRegular,y.unreversed)) =
      some (36500,0,13542,73100) ∧
    (portfolioFundReturn residentGain).map (·.annual.recognized.california.capital.long) = some 73100 :=
  by decide +kernel

theorem federal_and_state_for_electing_holder :
    (portfolioFundReturn semiPaidQef).map (fun y =>
      (y.annual.recognized.federal.ordinary,y.annual.recognized.california.net,y.closingUS,y.closingState)) =
      some (16500,8000,some 114000,some 100000) ∧
    (portfolioFundReturn newResidentSale).map (·.annual.recognized.federal.capital.long) = some 50 :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
