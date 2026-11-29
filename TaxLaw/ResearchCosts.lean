import TaxLaw.SourceReading

namespace TaxLaw.Research
open SourceReading Lean

/-- Cumulative whole-dollar allocation. Deduct the difference of
    successive cumulative totals so the last period clears the basis. -/
def recognized (cost termMonths elapsed : Nat) :=
  if elapsed ≥ termMonths then cost else
    min cost ((cost * elapsed + termMonths/2)/termMonths)

structure Schedule where
  otherwiseTradeResearchOrSoftware : Bool
  landOrDepreciableAcquisitionOrMineralExploration : Bool
  outsideUSPossessions : Bool
  basisAfterCredit : Nat
  electDeferralMonths : Option Nat
  monthsSinceFirstBenefit : Nat
  monthsSinceMidpoint : Nat

def usable (x : Schedule) := x.otherwiseTradeResearchOrSoftware &&
  !x.landOrDepreciableAcquisitionOrMineralExploration

def accumulated (state : Bool) (x : Schedule) :=
  if !state && x.outsideUSPossessions then recognized x.basisAfterCredit 180 x.monthsSinceMidpoint
  else match x.electDeferralMonths with
  | none => x.basisAfterCredit
  | some n => recognized x.basisAfterCredit n x.monthsSinceFirstBenefit

def track (s : Bool) (x : Schedule) := (accumulated s x,x.basisAfterCredit-accumulated s x)
def foreign : Article "US:174" :=
  ⟨direct (fun x => usable x && x.outsideUSPossessions) (track false)⟩
def electionOK (x : Schedule) := !x.electDeferralMonths.any (· < 60)
def domestic : Article "US:174A" := ⟨direct (fun x => usable x &&
  !x.outsideUSPossessions && electionOK x) (track false)⟩
def companyResearch : Article "CA:24365" :=
  ⟨direct (fun x => usable x && electionOK x) (track true)⟩

theorem foreign_first (x : Schedule) (f : x.outsideUSPossessions = true)
    (mid : x.monthsSinceMidpoint = 6) :
    accumulated false x = (x.basisAfterCredit+15)/30 := by
  simp [accumulated,recognized,mid,f]; omega

theorem final_month (b n : Nat) : recognized b n n = b := by simp [recognized]

structure History where
  current : Nat
  first : Nat
  second : Nat
  third : Nat
  deriving Repr, ToJson, FromJson

def noPrior (x : History) := x.first == 0 || x.second == 0 || x.third == 0

/-- Costs have already passed the geographic, §41(b) and (d) tests.
    Simplified credit on current QREs only, without basic or energy. -/
def asc (state : Bool) (x : History) :=
  if noPrior x then
    (x.current * (if state then 13 else 60)+500)/1000
  else ((6*x.current-x.first-x.second-x.third)*(if state then 3 else 14)+300)/600

theorem no_growth (x : History) (state : Bool) (ok : noPrior x = false)
    (h : 6*x.current ≤ x.first+x.second+x.third) :
    asc state x = 0 := by
  have z : 6*x.current-x.first-x.second-x.third = 0 := by omega
  simp [asc,z,ok]

theorem break_history (x : History) (e : x.second = 0) :
    asc true x = (x.current*13+500)/1000 ∧ asc false x = (x.current*6+50)/100 := by
  simp [asc,noPrior,e]; omega

inductive Method where
  | simplified (x : History)
  | regular (qualifyingCost : Nat) (fixedBaseBP : Nat) (averageGross : Nat)

def regular (s : Bool) (cost baseBP receipts : Nat) :=
  let base := max (cost*5000) (min baseBP 1600 * receipts)
  ((cost*10000-base) * (if s then 15 else 20) + 500000)/1000000

def alternatives (state : Bool) := direct (fun _ : Method => true)
  (fun t => match t with
    | .simplified h => asc state h | .regular c p r => regular state c p r)
def increase : Article "US:41" := ⟨alternatives false⟩
def stateCredit : Article "CA:17052.12" := ⟨alternatives true⟩
def companyCredit : Article "CA:23609" := ⟨alternatives true⟩

structure Offset where
  gross : Nat
  timelyReducedCreditElection : Bool
  deriving Repr, ToJson, FromJson

structure Coordination where
  reducesExpense : Nat
  earned : Nat
  deriving Repr, ToJson, DecidableEq

def coordinate (rateBP : Nat) (x : Offset) : Coordination :=
  if x.timelyReducedCreditElection then
    ⟨0,(x.gross*(10000-rateBP)+5000)/10000⟩ else ⟨x.gross,x.gross⟩

theorem election (r : Nat) (x : Offset) :
    ((coordinate r x).reducesExpense = 0 ∨ (coordinate r x).earned = x.gross) := by
  unfold coordinate; split <;> simp

def creditOrExpense : Article "US:280C" :=
  ⟨direct (fun _ => true) (coordinate 2100)⟩
def personReduced : Article "CA:17270" :=
  ⟨direct (fun _ => true) (coordinate 1230)⟩
inductive Kind where
  | regular | bank | sCorp
def caOffset (kind : Kind) :=
  coordinate (match kind with | .regular => 884 | .bank => 1084 | .sCorp => 150)
def stateReduced : Article "CA:24440" :=
  ⟨direct (fun _ : Kind × Offset => true) (fun x => caOffset x.1 x.2)⟩

/-- Ordinary standalone C with no other credit and full $25,000 amount. -/
def corpRoom (netIncomeTax : Nat) := netIncomeTax-((netIncomeTax-25000+2)/4)
def generalBusiness : Article "US:38" := ⟨direct (fun _ : Nat × Nat => true)
  (fun x => min (corpRoom x.1) x.2)⟩

theorem tax_after_credits (tax credit : Nat) :
    tax-min (corpRoom tax) credit ≥ (tax-25000+2)/4 := by unfold corpRoom; omega

end TaxLaw.Research
