import TaxLaw.CarrierReceipts
namespace TaxLaw.Insurers
open Lean SourceReading

-- Nationwide ocean business. "otherParticipantRefunds" excludes anything already
-- in returned; general expenses include unallocated salaries and taxes.
structure Port where
  year : Nat
  grossWrittenCA : Nat
  grossWrittenUS : Nat
  returned : Nat
  policyNotTaken : Nat
  cededPremiums : Nat
  unearnedOpen : Nat
  unearnedClose : Nat
  losses : Nat
  collectableClaimsAndSalvage : Nat
  directExpensesWithLossAdjustment : Nat
  reimbursableExpenses : Nat
  generalUnallocated : Nat
  netWrittenAllLines : Nat
  otherParticipantRefunds : Nat
  deriving Repr, ToJson, FromJson

def net (y : Port) := y.grossWrittenUS - (y.returned + y.policyNotTaken + y.cededPremiums)
def regularBook (y : Port) :=
  y.grossWrittenCA ≤ y.grossWrittenUS && y.grossWrittenUS > 0 && y.netWrittenAllLines > 0 &&
  y.returned+y.policyNotTaken+y.cededPremiums ≤ y.grossWrittenUS && net y ≤ y.netWrittenAllLines &&
  y.reimbursableExpenses ≤ y.directExpensesWithLossAdjustment && y.collectableClaimsAndSalvage ≤ y.losses
def earned (y : Port) : Int := (net y : Int) + y.unearnedOpen-y.unearnedClose
def loss (y : Port) := y.losses-y.collectableClaimsAndSalvage
def specific (y : Port) := y.directExpensesWithLossAdjustment-y.reimbursableExpenses
def overheadCents (y : Port) :=
  (100*y.generalUnallocated*net y + y.netWrittenAllLines/2)/y.netWrittenAllLines
def expenseCents (y : Port) := 100*specific y + overheadCents y
def deductibleExpenses (y : Port) := min (expenseCents y) (40*y.grossWrittenUS)
def profitCents (y : Port) : Int :=
  100*(earned y-loss y-y.otherParticipantRefunds)-deductibleExpenses y

def currentYearOfProfit : Article "CA:12072" := ⟨direct regularBook Port.year⟩
def seaProfits : Article "CA:12073" := ⟨direct regularBook profitCents⟩
def netPremiums : Article "CA:12074" := ⟨direct regularBook earned⟩
def seaLosses : Article "CA:12075" := ⟨direct regularBook loss⟩
def seaExpenses : Article "CA:12076" := ⟨direct regularBook expenseCents⟩
def seaSpecific : Article "CA:12077" := ⟨direct regularBook specific⟩
def seaGeneral : Article "CA:12078" := ⟨direct regularBook overheadCents⟩
def seaRefunds : Article "CA:12106" := ⟨direct regularBook profitCents⟩

theorem expenses_limited (y : Port) : deductibleExpenses y ≤ 40*y.grossWrittenUS ∧
    profitCents {y with otherParticipantRefunds := 0} - profitCents y =
      100*(y.otherParticipantRefunds:Int) := by
  constructor
  · exact Nat.min_le_right ..
  · simp only [profitCents,earned,loss,net,deductibleExpenses,expenseCents,specific,overheadCents]
    omega

structure Sea where
  consecutiveYearsHere : Nat
  latestFirst : List Port
  bookScopeAndHistoryEstablished : Bool
  deriving Repr, ToJson, FromJson

def completeSea (p : Sea) :=
  p.bookScopeAndHistoryEstablished && p.consecutiveYearsHere > 0 &&
    (p.latestFirst.map Port.year == [2025,2024,2023].take (min 3 p.consecutiveYearsHere)) &&
    p.latestFirst.all regularBook &&
    (p.latestFirst.zip p.latestFirst.tail).all (fun pair => pair.1.unearnedOpen == pair.2.unearnedClose)

def weighted (years : List Port) :=
  let us := (years.map Port.grossWrittenUS).sum
  let ca := (years.map Port.grossWrittenCA).sum
  let d := us * years.length * 20
  ((years.map profitCents).sum.toNat * ca + d/2)/d

def pooled (p : Sea) :=
  if p.consecutiveYearsHere < 3 then p.latestFirst.take 1 else p.latestFirst
def catchUp (years annual prior : Nat) : Int :=
  if years == 3 then 2*(annual:Int)-prior else 0

structure PortLine where
  year : Nat
  premiumsEarned : Int
  lossesNet : Nat
  expensesCents : Nat
  expensesUsedCents : Nat
  profitCents : Int
  deriving DecidableEq, Repr, ToJson
structure SeaResult where
  used : List PortLine
  grossCA : Nat
  grossUS : Nat
  computedCents : Nat
  correctionCents : Int
  netTaxCents : Int
  deriving DecidableEq, Repr, ToJson

def bySea (p : Sea) : SeaResult :=
  let ys := pooled p
  let t := weighted ys
  let adj := catchUp p.consecutiveYearsHere t ((ys.tail.map (fun y => weighted [y])).sum)
  let lines := ys.map (fun y =>
    ⟨y.year,earned y,loss y,expenseCents y,deductibleExpenses y,profitCents y⟩ : Port → PortLine)
  ⟨lines,(ys.map Port.grossWrittenCA).sum,(ys.map Port.grossWrittenUS).sum,t,adj,(t:Int)+adj⟩

def marineTax (p : Sea) : Except String SeaResult :=
  if completeSea p then .ok (bySea p)
  else .error "Supply US ocean underwriting history, CA and US written premiums, class overhead and connected successive years. The first two provisional assessments must equal the single-year formula."

def seaBasis : Article "CA:12101" := ⟨direct completeSea bySea⟩
def seaPeriod : Article "CA:12103" := ⟨direct completeSea pooled⟩
def seaAmount : Article "CA:12104" :=
  ⟨direct (fun p => completeSea p && p.consecutiveYearsHere ≥ 3) (fun p => weighted (pooled p))⟩
def seaAdjustment : Article "CA:12105" :=
  ⟨direct (fun p => completeSea p && p.consecutiveYearsHere ≤ 3) bySea⟩

theorem previous_years_equalized (annual prior : Nat) :
    (prior:Int) + annual + catchUp 3 annual prior = 3*(annual:Int) ∧
    catchUp 4 annual prior = 0 := by simp [catchUp]; omega

def newPort (yr us ca claims directCost : Nat) : Port :=
  ⟨yr,ca,us,30000,10000,60000,60000,60000,claims,30000,directCost,6000,200000,2500000,10000⟩
def seaDemo (years : Nat) (storm := false) : Sea :=
  ⟨years,([newPort 2025 1200000 180000 (if storm then 1550000 else 350000) 405000,
            newPort 2024 1000000 200000 750000 280000,
            newPort 2023 800000 100000 250000 120000].take years),true⟩
end TaxLaw.Insurers
