import TaxLaw.UsefulLife
import TaxLaw.InterestReturn

/-! One new domestic machine in a calendar year. Compute MACRS without
    the optional tables. For the C corporation take California straight
    line, seven years, no salvage, held and used for the last six months.
    For the individual take MACRS in both places. -/
namespace TaxLaw.Machine
open Lean TaxCode.Individual

inductive StateMethod where
  | firstYear20 | section179 (elected : Nat)
  deriving Repr, ToJson, FromJson

structure Input where
  acquisition : California.Date
  price : Nat
  federal179 : Nat
  california : StateMethod
  kElection : Choice
  /-- No prior binding contract, all cost is fresh adjusted basis.
      Purchased from an unrelated seller, new seven-year equipment
      used 100% in this active business since July 1. No other
      acquisitions, ADS, listed property, credits, carry or aggregation. -/
  soleNewSevenYearMachineSinceJulyFirstConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure Ledger where
  immediate : Nat
  suspended : Nat
  bonus : Nat
  ordinary : Nat
  left : Nat
  deriving DecidableEq, Repr, ToJson

def total (l : Ledger) := l.immediate+l.bonus+l.ordinary

/-- Multiplier in units of 50%. Half-year over seven years.
    Round each separately reported deduction to whole dollars. -/
def book (basis current suspended bonusPct multiple : Nat) : Ledger :=
  let after := basis-current-suspended
  let bonus := min after ((after*bonusPct+50)/100)
  let remaining := after-bonus
  let ordinary := min remaining ((remaining*multiple+14)/28)
  ⟨current,suspended,bonus,ordinary,remaining-ordinary⟩

theorem conserved (basis current suspended pct multiple : Nat) (fits : current+suspended ≤ basis) :
    let l := book basis current suspended pct multiple
    total l+l.left+l.suspended = basis ∧
    total l+(sold l.left l.suspended).1 = basis := by
  simp only [book,sold,total]; omega

theorem full_bonus (b x y m : Nat) (ok : x+y ≤ b) :
    let l := book b x y 100 m
    total l = b-y ∧ l.left = 0 ∧ l.ordinary = 0 := by
  simp only [book,total]; omega

structure Books where
  federal : Ledger
  california : Ledger
  caAMT : Ledger
  deriving DecidableEq, Repr, ToJson

def ledgers (x : Input) (company : Bool) : Except String Books := do
  if !x.soleNewSevenYearMachineSinceJulyFirstConfirmed || !x.acquisition.valid2025 ||
      x.acquisition.stamp > 20250701 || x.price == 0 ||
      (x.kElection == .transition && x.acquisition.stamp ≤ 20250119) ||
      x.federal179 > min x.price (ceiling false x.price) then
    throw "Review 2025 acquisition, July service, seven-year class, bonus eligibility and election limits"
  let e ← match x.california with
    | .firstYear20 =>
      if company then pure (additional ⟨true,x.acquisition.stamp,7,x.price,0⟩)
      else throw "RTC 24356(a) is a corporate election"
    | .section179 n =>
      if n ≤ min x.price (ceiling true x.price) then pure n
      else throw "The California §179 election exceeds the remaining dollar limit"
  let rate := bonusRate x.acquisition.stamp x.kElection false
  return ⟨book x.price x.federal179 0 rate 4,book x.price e 0 0 (if company then 2 else 4),
    book x.price e 0 0 (if company then 2 else 3)⟩

structure Firm where
  company : Corp.Corporation2025
  machine : Input
  ordinaryCAllActiveExemptCAMTBEATAndCaliforniaSLConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure FirmResult where
  asset : Books
  company : Corp.Both
  deriving Repr, ToJson

def linkedFirm (r : Firm) : Except String FirmResult := do
  let f := r.company
  let .allHere := f.state.apportionment | throw "Only an all-California company"
  if !r.ordinaryCAllActiveExemptCAMTBEATAndCaliforniaSLConfirmed ||
      f.state.solicitation.isSome || f.nonbusinessHere != 0 || f.nonbusinessElsewhere != 0 ||
      f.us.retained.isSome || f.us.erosion.benefits != 0 then throw "Review corporate depreciation"
  let b ← ledgers r.machine true
  let us := total b.federal
  let ca := total b.california
  let v ← Corp.calculate (Interest.deductCompany f us ca)
  if (us:Int)+v.caTaxDeductibleFederally > f.operatingProfit+f.federalAdjustment ||
      ca > f.operatingProfit+f.stateAdjustmentBeforeSourcing then
    throw "Insufficient active business income or loss requires year-by-year carry analysis"
  return ⟨b,v⟩

structure Business where
  owner : Personal.Input
  machine : Input
  receipts : Nat
  activeProfitBeforeMachine : Nat
  currentIncomeAndUnrestrictedQBIConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure BusinessResult where
  asset : Books
  owner : Personal.Output
  deriving Repr, ToJson

def linkedBusiness (r : Business) : Except String BusinessResult := do
  let x := r.owner
  let h := x.base.household
  let c := x.base.california
  let p := r.activeProfitBeforeMachine
  let b ← ledgers r.machine false
  let us := total b.federal
  let ca := total b.california
  if !r.currentIncomeAndUnrestrictedQBIConfirmed || c.residence.source?.isSome ||
      h.filing != .single || h.seIncome != 0 || h.qbi != 0 || x.selfEmployment?.isSome ||
      c.preferences.business.isSome || x.child.isSome || x.investmentLoan?.isSome ||
      r.machine.kElection == .electOut || p > r.receipts || p < max ca us then
    throw "Review loss, active income, AMT, and all receipts for this one resident Schedule C"
  let person := {h with seIncome := (p:Int)-us}
  let state := {c with
    adjustments := Interest.stateChange c.adjustments ((us:Int)-ca),
    preferences := {c.preferences with
      business := some ⟨r.receipts,(p:Int)-ca-A.halfSeTax person,(ca:Int)-total b.caAMT⟩}}
  let result ← Personal.calculate {x with base := {x.base with household := person,california := state}}
  return ⟨b,result⟩

def object (day : Nat) (method : StateMethod := .section179 25000) : Input :=
  ⟨⟨2025,1,day⟩,35000,0,method,.ordinary,true⟩

def firm (day : Nat) (alternative := false) : Firm :=
  ⟨Cases.company,object day (if alternative then .firstYear20 else .section179 25000),true⟩
def shop (day : Nat) (receipts := 1000000) : Business :=
  ⟨Cases.baseline,object day,receipts,80000,true⟩

structure Annual where
  state : Bool
  facts : Year
  singleTaxpayerAndAllEligibleAmountsConfirmed : Bool
  deriving Repr, ToJson, FromJson

def annual (x : Annual) : Except String Split :=
  if x.singleTaxpayerAndAllEligibleAmountsConfirmed && valid x.state x.facts then .ok (split x.state x.facts)
  else .error "Check full business cost, per-item eligibility, status and active income before §179"

def income (n : Nat) : Annual := ⟨true,⟨203000,20000,15000,n⟩,true⟩

end TaxLaw.Machine
