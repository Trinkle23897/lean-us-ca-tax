import TaxLaw.EducationFunds
import TaxLaw.ExemptDividends

namespace TaxLaw.Funds
open Lean SourceReading

structure Position where
  value : Nat
  outstandingVoteBP : Nat
  deriving Repr, ToJson, FromJson

structure Quarter where
  cashGovAndOtherRIC : Nat
  securitiesByIssuer : List Position
  otherAssets : Nat
  maxAdjustedSingleIssuer : Nat
  maxControlledSimilarGroup : Nat
  qualifiedPublicPartnerships : Nat
  deriving Repr, ToJson, FromJson

def assets (q : Quarter) :=
  q.cashGovAndOtherRIC + (q.securitiesByIssuer.map Position.value).sum + q.otherAssets
def smallIssuer (total : Nat) (p : Position) :=
  if p.value*20 ≤ total && p.outstandingVoteBP ≤ 1000 then p.value else 0
def diversified (q : Quarter) :=
  let all := assets q
  let part := q.cashGovAndOtherRIC + (q.securitiesByIssuer.map (smallIssuer all)).sum
  2*part ≥ all && 4*q.maxAdjustedSingleIssuer ≤ all &&
    4*q.maxControlledSimilarGroup ≤ all && 4*q.qualifiedPublicPartnerships ≤ all
def coherent (q : Quarter) :=
  assets q > 0 && q.securitiesByIssuer.all (fun a =>
    a.outstandingVoteBP ≤ 10000 && a.value ≤ q.maxAdjustedSingleIssuer) &&
    [q.maxAdjustedSingleIssuer,q.maxControlledSimilarGroup,q.qualifiedPublicPartnerships].all (· ≤ assets q)

theorem entire_position (t : Nat) (p : Position)
    (h : t < p.value*20 ∨ p.outstandingVoteBP > 1000) :
    smallIssuer t p = 0 := by simp [smallIssuer]; omega

structure Repair where
  alreadyPassedPriorQuarter : Bool
  acquisitionDiscrepancy : Bool
  daysAfterCloseToFix : Option Nat
  timelyCureAfterIdentification : Bool
  failingAssets : Nat
  scheduleAndReasonableCause : Bool
  netIncomeDuringFailure : Nat
  deriving Repr, ToJson, FromJson
inductive Route where
  | passed | fluctuations | within30 | minor | reliefTax | failed
  deriving Repr, ToJson, DecidableEq

def smallFailure (bad total : Nat) :=
  100*bad ≤ total && bad ≤ 10000000
def resolution (pass minorAvailable : Bool) (total : Nat) (r : Repair) :=
  if pass then Route.passed
  else if r.alreadyPassedPriorQuarter && !r.acquisitionDiscrepancy then .fluctuations
  else if r.acquisitionDiscrepancy && r.daysAfterCloseToFix.any (· ≤ 30) then .within30
  else if !r.timelyCureAfterIdentification then .failed
  else if minorAvailable && smallFailure r.failingAssets total then .minor
  else if r.scheduleAndReasonableCause then .reliefTax else .failed

def regular (ca : Bool) (base : Nat) := DRD.ratio (if ca then 884 else 2100) 10000 base
def assetLevy (ca : Bool) (status : Route) (net : Nat) :=
  if status == .reliefTax then max (if ca then 12500 else 50000) (regular ca net) else 0
theorem relief_floors (net : Nat) :
    12500 ≤ assetLevy true .reliefTax net ∧ 50000 ≤ assetLevy false .reliefTax net := by
  simp [assetLevy]; omega
theorem minor_limits (bad total : Nat) : smallFailure bad total ↔
    bad ≤ min (total/100) 10000000 := by simp [smallFailure]; omega

structure Portfolio where
  closing : Quarter
  cure : Repair
  deriving Repr, FromJson, ToJson
def assess (p : Portfolio) :=
  resolution (diversified p.closing) true (assets p.closing) p.cure

structure IncomeTest where
  qualified : Nat
  other : Nat
  scheduleReasonableCause : Bool
  deriving Repr, ToJson, FromJson
def income90 (g : IncomeTest) : Bool := 9*g.other ≤ g.qualified
def incomeLevy (ca : Bool) (g : IncomeTest) :=
  if !ca && g.scheduleReasonableCause then (9*g.other-g.qualified+4)/9 else 0

theorem income_cure_difference (g : IncomeTest) :
    incomeLevy true g = 0 ∧
    (income90 g ↔ 90*(g.other+g.qualified) ≤ 100*g.qualified) := by
  simp [incomeLevy,income90]; omega

structure Fund where
  domesticallyRegisteredEligibleAndElection : Bool
  income : IncomeTest
  year : List Portfolio
  stockGroupingAndAllFourClosingsConfirmed : Bool
  deriving Repr, ToJson, FromJson
structure Qualification where
  incomePassedDirectly : Bool
  quarters : List Route
  qualifies851 : Bool
  incomeFailureTaxUS : Nat
  incomeFailureTaxCA : Nat
  assetFailureTaxUS : Nat
  assetFailureTaxCA : Nat
  deriving Repr, ToJson, DecidableEq
def qualifies (x : Fund) :=
  x.domesticallyRegisteredEligibleAndElection && (income90 x.income || x.income.scheduleReasonableCause) &&
    x.year.length == 4 && x.year.all (fun p => assess p != .failed)
def checkQuarter (s : Portfolio) :=
  coherent s.closing && s.cure.failingAssets ≤ assets s.closing &&
    (diversified s.closing || s.cure.failingAssets > 0)
def valid (x : Fund) :=
  x.stockGroupingAndAllFourClosingsConfirmed && x.year.length == 4 &&
    x.year.all checkQuarter && x.income.qualified+x.income.other > 0
def assetTax (ca : Bool) (x : Fund) :=
  (x.year.map (fun p => assetLevy ca (assess p) p.cure.netIncomeDuringFailure)).sum
def evaluate (x : Fund) : Qualification :=
  ⟨income90 x.income,x.year.map assess,qualifies x,incomeLevy false x.income,
    incomeLevy true x.income,assetTax false x,assetTax true x⟩

def type851 : Article "US:851" := ⟨direct valid evaluate⟩
def CaliforniaM : Article "CA:24870" := ⟨direct valid qualifies⟩

def portfolio (late := 30) (shortfall := 0) : Fund :=
  let a : Quarter := ⟨5000000,[⟨2500000,400⟩,⟨2500000,500⟩],0,2500000,0,0⟩
  let b : Quarter := {a with securitiesByIssuer := [⟨2500001,400⟩,⟨2499999,500⟩],
                             maxAdjustedSingleIssuer := 2500001}
  let r : Repair := ⟨true,true,some late,true,2500001,true,200000⟩
  let clean : Portfolio := ⟨a,{r with failingAssets := 0,netIncomeDuringFailure := 0}⟩
  ⟨true,⟨900000,100000+shortfall,true⟩,[clean,⟨b,r⟩,clean,clean],true⟩
theorem one_day_cure :
    assetTax false (portfolio 30) = 0 ∧ assetTax false (portfolio 31) = 50000 ∧
    assetTax true (portfolio 31) = 17680 ∧ incomeLevy false (portfolio 31 5000).income = 5000 :=
    by decide +kernel
end TaxLaw.Funds
