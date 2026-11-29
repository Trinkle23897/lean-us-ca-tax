import TaxLaw.CorporateAllowances
import TaxLaw.CombinedReporting

namespace TaxLaw.DRD
open SourceReading Lean

/-- Preserve the printed calculation for comparison only. FTB
    Notice 2006-4 withdraws Legal Ruling 376 after Farmer Bros. -/
def printed24402 (vote : Stake) (otherwiseQualifiedUnderPrintedRule : Nat) :=
  let pct := if held vote 5001 then 100 else if held vote 2000 then 80 else 70
  ratio pct 100 otherwiseQualifiedUnderPrintedRule

def ordinaryCA (s : Stake) (amount : Nat) : Nat × Nat := (printed24402 s amount,0)

theorem court_override (s : Stake) (n : Nat) : (ordinaryCA s n).2 = 0 := rfl

def otherDividends : Article "CA:24402" := ⟨direct (fun p : Stake × Nat => validStake p.1)
  (fun p => ordinaryCA p.1 p.2)⟩

structure Insurer where
  constitutionalInsurer : Bool
  leastClassOwnershipBPAtPayment : Nat
  dividend : Nat
  /-- Two ratios for §24410(d)(1) computed on the prescribed group
      premiums and casualty risk/life reserves, net of exceptions. -/
  memberPremiumBP : Nat
  memberRiskBP : Nat
  groupAveragePremiumAfterAdjustments : Nat
  groupAverageIncomeAfterAdjustments : Nat
  deriving Repr, ToJson, FromJson

def validInsurer (p : Insurer) :=
  p.leastClassOwnershipBPAtPayment ≤ 10000 && p.memberPremiumBP ≤ 10000 &&
  p.memberRiskBP ≤ 10000 && p.groupAverageIncomeAfterAdjustments > 0

def qualifiedInsurance (x : Insurer) :=
  let external := x.dividend-ratio (max x.memberPremiumBP x.memberRiskBP) 10000 x.dividend
  let prem := x.groupAveragePremiumAfterAdjustments
  let inc := x.groupAverageIncomeAfterAdjustments
  if !x.constitutionalInsurer || x.leastClassOwnershipBPAtPayment < 8000 || prem*10 ≤ inc then 0
  else if prem*10 ≥ inc*7 then external else min external (ratio (prem*10) (inc*7) external)

def insurance (x : Insurer) := ratio 85 100 (qualifiedInsurance x)
def insurerDividends : Article "CA:24410" := ⟨direct validInsurer insurance⟩

theorem insurance_ten (x : Insurer) (low : x.groupAveragePremiumAfterAdjustments*10 ≤ x.groupAverageIncomeAfterAdjustments) :
    insurance x = 0 := by simp [insurance,qualifiedInsurance,low,ratio]

structure Project where
  unrelatedCommission : Bool
  costForRealAlteration : Nat
  totalPerformanceCost : Nat
  operationsRentLeaseOrDepletion : Bool
  siteDeterminedByNatureNotContract : Bool
  deriving Repr, ToJson, FromJson

def buildingProject (p : Project) :=
  p.unrelatedCommission && 2*p.costForRealAlteration > p.totalPerformanceCost &&
    !p.operationsRentLeaseOrDepletion && p.siteDeterminedByNatureNotContract

structure Edge where
  waterEdgeReport : Bool
  usPropertyBP : Nat
  usPayrollBP : Nat
  usSalesBP : Nat
  voteOfGroupBP : Nat
  grossReceived : Nat
  otherDeductionOr25106 : Nat
  remainingFromProject : Nat
  work : Project
  deriving Repr, ToJson, FromJson

def qualifies (x : Edge) := x.waterEdgeReport && x.voteOfGroupBP > 5000 &&
  x.usPropertyBP+x.usPayrollBP+x.usSalesBP < 6000

def edge (x : Edge) :=
  let openDividends := x.grossReceived-x.otherDeductionOr25106
  let extra := if buildingProject x.work then min openDividends x.remainingFromProject else 0
  if qualifies x then extra + ratio 3 4 (openDividends-extra) else 0

theorem no_double_elimination (e : Edge) (h : e.otherDeductionOr25106 ≤ e.grossReceived) :
    edge e + e.otherDeductionOr25106 ≤ e.grossReceived := by
  cases b : buildingProject e.work <;> simp [edge,b,ratio] <;> split <;> omega

theorem cutoffs (e : Edge)
    (low : e.voteOfGroupBP ≤ 5000 ∨ e.usPropertyBP+e.usPayrollBP+e.usSalesBP ≥ 6000) :
    edge e = 0 := by
  rcases low with h | h <;> simp [edge,qualifies,Nat.not_lt.mpr h]

def validEdge (e : Edge) :=
  max e.usSalesBP (max e.usPayrollBP e.usPropertyBP) ≤ 10000 && e.voteOfGroupBP ≤ 10000 &&
  e.otherDeductionOr25106+e.remainingFromProject ≤ e.grossReceived &&
  e.work.costForRealAlteration ≤ e.work.totalPerformanceCost
def internationalGroup : Article "CA:24411" := ⟨direct validEdge edge⟩

inductive Schedule where
  | edge (entry : Edge) | insurance (entry : Insurer)
  deriving Repr, ToJson, FromJson

structure Item where
  electionAndRatiosIncludingAllFactorsAvailableConfirmed : Bool
  kind : Schedule
  deriving Repr, ToJson, FromJson

structure ItemResult where
  gross : Nat
  alreadyRemoved : Nat
  qualified : Nat
  scheduleH : Nat
  includedAfterSpecial : Nat
  deriving Repr, ToJson, DecidableEq

def special (i : Item) : Except String ItemResult := do
  if !i.electionAndRatiosIncludingAllFactorsAvailableConfirmed then
    throw "Review elections, absent factors, instruments, geographic and earning sources"
  match i.kind with
  | .edge e =>
    if !validEdge e then throw "Review amounts already deducted or eliminated and US factor percentages"
    let n := e.grossReceived-e.otherDeductionOr25106
    return ⟨e.grossReceived,e.otherDeductionOr25106,if qualifies e then n else 0,edge e,n-edge e⟩
  | .insurance p =>
    if !validInsurer p then throw "Need valid stock classes and adjusted insurer averages"
    return ⟨p.dividend,0,qualifiedInsurance p,insurance p,p.dividend-insurance p⟩

def construct (sales : Nat) (cost := 50001) : Item :=
  ⟨true,.edge ⟨true,2000,2000,sales,5001,100000,20000,30000,⟨true,cost,100000,false,true⟩⟩⟩
def insurer (n : Nat) (owned := 8000) : Item :=
  ⟨true,.insurance ⟨true,owned,100000,0,0,n,100000⟩⟩

end TaxLaw.DRD
