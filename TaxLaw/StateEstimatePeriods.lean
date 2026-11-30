import TaxLaw.IndividualEstimateLaw

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw Payments

def stateParts (year cents : Nat) : Four :=
  if year == 2009 then
    let a := (3*cents+9)/10
    let b := (6*cents+9)/10
    let c := (8*cents+9)/10
    ⟨a,b-a,c-b,cents-c⟩
  else installments .california cents

theorem total_after_2008 (year cents : Nat) : (stateParts year cents).sum=cents := by
  unfold stateParts
  split
  · simp only [Four.sum]; omega
  · exact conservation _ _

def stateTarget (year : Nat) (income : Four) :=
  if year == 2009 then
    Four.mk (27*income.first) (54*income.second) (72*income.third) (90*income.last)
  else targets .california income

def dates191361 (year dollars : Nat) (annualAI : Four) : Plan Effect :=
  let amended := year ≥ 2009
  let old := year == 2009
  let now := year ≥ 2010
  let v := stateParts year (100*dollars)
  let t := stateTarget year annualAI
  ⟨"19136.1",[
    bands amended v,
    taxLine old "Apply the 2009 installment percentages.",
    installmentLine old v.first ++ installmentLine old v.second,
    installmentLine old v.third ++ installmentLine old v.last,
    taxLine now "Apply the post-2009 ordinary installment amounts.",
    installmentLine now v.first,installmentLine now v.second,
    installmentLine now v.third,installmentLine now v.last,
    bands (amended && v.sum ≤ t.last) (season v t) ++
      missingEstimate (amended && v.sum>t.last) "The regular annual requirement exceeds the final annualization target.",
    bands old t,bands now t]⟩

structure CAEstimateYear where
  year : Nat
  imposedOn : Date
  agi : Int
  separate : Bool
  nonresident : Bool
  group18537 : Bool
  taxIncludingApplicableSurcharge : Nat
  minimumTax : Nat
  creditsExcluding19002a : Nat
  withheld : Nat
  prior : Option Prior
  farmerOrFisher : Bool
  underpaymentCents : Nat
  currentOperativeNewLawCents : Nat
  nonoverlappingEitcFactorReductionCents : Nat
  deriving Repr, ToJson, FromJson

def caBaseForEstimate (x : CAEstimateYear) :=
  x.taxIncludingApplicableSurcharge+x.minimumTax-x.creditsExcluding19002a
def groupExempt (x : CAEstimateYear) := x.year≥2026 && x.nonresident && x.group18537
def validEstimateFacts (x : CAEstimateYear) :=
  x.imposedOn.valid && x.imposedOn.year≥x.year && (!x.group18537 || x.nonresident)
def exemptEstimate (x : CAEstimateYear) :=
  groupExempt x || exempt .california x.separate (caBaseForEstimate x)
    (Additions.deposits x.prior x.withheld [])
def requiredEstimate (x : CAEstimateYear) :=
  if exemptEstimate x then 0
  else if x.farmerOrFisher then
    farmerAnnual .california x.separate x.agi (caBaseForEstimate x) x.prior
  else
    safeCents .california x.separate x.agi (caBaseForEstimate x)
      (Additions.deposits x.prior x.withheld [])

/-- Protection attaches only to the part of an unpaid installment caused
    by a covered change. Prevent overlap and cap it at unpaid principal. -/
def protected19136 (x : CAEstimateYear) : Nat :=
  let newLaw := if x.imposedOn.stamp ≥ 20050101 then x.currentOperativeNewLawCents else 0
  let reduced := if x.imposedOn.stamp ≥ 20160101 then x.nonoverlappingEitcFactorReductionCents else 0
  min x.underpaymentCents (newLaw+reduced)

theorem causation_caps_protection (x : CAEstimateYear) :
    protected19136 x ≤ x.underpaymentCents ∧
    protected19136 x ≤ x.currentOperativeNewLawCents+x.nonoverlappingEitcFactorReductionCents := by
  simp only [protected19136]
  grind

def applies19136 (x : CAEstimateYear) : Plan Effect :=
  let basis := validEstimateFacts x
  let active := basis && !groupExempt x
  let ok := active && x.year ≥ 2009
  let newLaw := active && x.imposedOn.stamp ≥ 20050101
  let earned := active && x.imposedOn.stamp ≥ 20160101
  ⟨"19136",[
    taxUnless basis (groupExempt x) "Apply §6654 subject to state substitutions." ++
      installmentLine ok (requiredEstimate x) ++
      missingEstimate (!basis) "Reconcile the dates and the nonresident group election.",
    taxLine active "Use §19521 for the applicable interest periods.",
    taxLine active "Displace the $1,000 federal exception.",
    baseLine ok (small .california x.separate) ++
      taxLine (ok && exemptEstimate x) "No addition after the state small-balance test.",
    baseLine ok (caBaseForEstimate x),
    baseLine active x.withheld,
    taxLine ok "Use prescribed percentages for deemed wage withholding. Actual payment dates require substantiation.",
    bands (ok && !x.farmerOrFisher) (stateParts x.year (100*x.withheld)),
    taxUnless (basis && x.nonresident) (groupExempt x) "Keep nonresident liability in scope.",
    installmentLine active (protected19136 x),
    installmentLine newLaw (min x.underpaymentCents x.currentOperativeNewLawCents),
    installmentLine earned (min x.underpaymentCents x.nonoverlappingEitcFactorReductionCents),
    taxLine newLaw "Apply the protection for a law chaptered and operative in the same year.",
    taxLine earned "Test a lower §17052 adjustment factor for a covered pre-repeal year.",
    taxLine ok "Apply the 2008 amendments for tax years beginning in 2009 or later.",
    taxLine ok "Apply the amended withholding rule for wages withheld from January 1, 2009.",
    taxLine (basis && groupExempt x) "A §18537 nonresident group election excludes the individual beginning in 2026."]⟩

def stateExample (agi : Int) : CAEstimateYear :=
  ⟨2025,⟨2026,5,5⟩,agi,false,false,false,82000,0,0,10000,
   some ⟨true,true,true,200000,10000,0⟩,false,330000,35000,0⟩

theorem million_dollar_cliff :
    requiredEstimate (stateExample 999999) = 1100000 ∧
    requiredEstimate (stateExample 1000000) = 7380000 ∧
    requiredEstimate {(stateExample 1000000) with nonresident:=true,group18537:=true} = 7380000 ∧
    requiredEstimate {(stateExample 1000000) with year:=2026,nonresident:=true,group18537:=true} = 0 :=
  by decide +kernel
end TaxLaw.IncomeDeductionsLaw
