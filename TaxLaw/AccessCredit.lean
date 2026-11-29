import TaxLaw.ResearchReturn
import TaxLaw.CreditRefund
import TaxLaw.WoodCut

namespace TaxLaw.Incentives
open SourceReading Lean
open California (Date)

inductive AccessKind where
  | barrier (facilityInService : Date)
  | interpreterOrAuralMeans | readerBrailleOrVisualMeans | adaptiveEquipment
  | other
  | similarServiceModificationMaterialOrEquipment
  deriving Repr, FromJson, ToJson

structure AccessExpense where
  kind : AccessKind
  cost : Nat
  reasonableNecessaryADAAndStandards : Bool
  deriving Repr, FromJson, ToJson

def accepted (x : AccessExpense) :=
  x.reasonableNecessaryADAAndStandards && match x.kind with
    | .barrier date => date.valid && date.stamp ≤ 19901105
    | .other => false
    | _ => true

def fullTime (hours weeks : Nat) := 30 ≤ hours && 20 ≤ weeks

structure Access where
  filedFederal : Bool
  filedHere : Bool
  previousNetGroupReceipts : Nat
  previousGroupFullTimeCount : Nat
  annualCosts : List AccessExpense
  businessTypeAggregationAndAllExpensesConfirmed : Bool
  deriving Repr, FromJson, ToJson

def small (x : Access) :=
  x.previousNetGroupReceipts ≤ 1000000 || x.previousGroupFullTimeCount ≤ 30

def total (x : Access) :=
  ((x.annualCosts.filter accepted).map AccessExpense.cost).sum

/-- Eligible expenditure bases before the two independently rounded
    half-rate credits. No spending qualifies in both bands. -/
def accessAmounts (expense : Nat) := (min 10000 (expense-250),min expense 250)

def elected (ca : Bool) (x : Access) := if ca then x.filedHere else x.filedFederal
def earnedAccess (ca : Bool) (x : Access) :=
  let band := accessAmounts (total x)
  if small x && elected ca x then ((if ca then band.2 else band.1)+1)/2 else 0

def accessible (ca : Bool) := direct Access.businessTypeAggregationAndAllExpensesConfirmed (earnedAccess ca)
def disabled : Article "US:44" := ⟨accessible false⟩
def barrierPersonal : Article "CA:17053.42" := ⟨accessible true⟩
def barrierCompany : Article "CA:23642" := ⟨accessible true⟩

theorem separate_bands (cost : Nat) :
    (accessAmounts cost).1+(accessAmounts cost).2 = min 10250 cost := by
  unfold accessAmounts; omega

/-- Standalone ordinary C corporation. No CAMT or BEAT, separate
    minima for both systems. The current-year California income tax
    liability is deductible federally in the same year. -/
structure Applied where
  company : Corp.Both
  requestedUS : Nat
  usedUS : Nat
  requestedCA : Nat
  usedCA : Nat
  surplusCA : Nat
  deriving Repr, ToJson

def oneCompany (code : String) (profitUS profitCA : Int) (us ca : Nat) :
    Except String Applied := do
  if ca > 5000000 && code != "23610.5" then throw "Review group cap and elections"
  let house := code == "23610.5"
  let under := Conform.statutoryBelow2025 true false code
  let c := {Cases.company.state with
    businessAboveTMT := if under then 0 else ca,
    businessBelowTMT := if under && !house then ca else 0,
    lowIncomeHousingCredit := if house then ca else 0}
  let x := {Cases.company with operatingProfit := profitUS,
                                stateAdjustmentBeforeSourcing := profitCA-profitUS, state := c}
  let before ← Corp.calculate x
  let r := Research.creditNet before us
  let used := before.federal.netTax-r.federal.netTax
  let localUsed := min ca r.california.credits.toNat
  return ⟨r,us,used,ca,localUsed,ca-localUsed⟩

structure Firm where
  plan : Access
  profitAfterFullExpense : Nat
  allCostsOtherwiseImmediatelyDeductibleSoleCorporation : Bool
  deriving Repr, FromJson, ToJson

structure Disability where
  qualified : Bool
  eligibleSpending : Nat
  federalExpenseAddBack : Nat
  stateExpenseAddBack : Nat
  outcome : Applied
  deriving Repr, ToJson

def company (q : Firm) : Except String Disability := do
  let s := q.plan
  if !q.allCostsOtherwiseImmediatelyDeductibleSoleCorporation ||
     !s.businessTypeAggregationAndAllExpensesConfirmed || q.profitAfterFullExpense > 10000000 ||
     !s.annualCosts.all (fun c => match c.kind with
       | .barrier d => d.valid && d.stamp ≤ 20251231
       | _ => true) then
    throw "Check disability-access categories, compliance, method and spending. Limit to one C corporation, all costs expensed"
  let u := earnedAccess false s
  let c := earnedAccess true s
  let result ← oneCompany "23642" (q.profitAfterFullExpense+u) (q.profitAfterFullExpense+c) u c
  if result.usedCA != c then throw "Review expense and basis for partly unclaimed or assigned access credits"
  return ⟨small s,total s,u,c,result⟩

def accessibleOffice (day count : Nat) : Firm :=
  let a : AccessExpense := ⟨.barrier ⟨1990,11,day⟩,10000,true⟩
  let b : AccessExpense := ⟨.interpreterOrAuralMeans,250,true⟩
  ⟨⟨true,true,1000001,count,[a,b],true⟩,120000,true⟩

theorem qualifying_expense :
    earnedAccess false (accessibleOffice 5 30).plan = 5000 ∧
    earnedAccess false (accessibleOffice 6 30).plan = 0 ∧
    earnedAccess true (accessibleOffice 6 30).plan = 125 ∧
    earnedAccess true (accessibleOffice 5 31).plan = 0 := by decide +kernel

end TaxLaw.Incentives
