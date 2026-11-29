import TaxLaw.SourceReading
import TaxLaw.Households

namespace TaxLaw.Sourced
open SourceReading California Lean

def notFullYear (r : Residence) := r.source?.isSome

def scope : Article "CA:17301" :=
  ⟨direct notFullYear (fun _ => "Apply FTB rules for deduction allocation and apportionment under §17041(i)(1).")⟩

structure Columns where
  residence : Residence
  adjustedDuringResidenceAllSources : Int
  adjustedWhileAwayArticle9andChapter11 : Int
  worldwide17072With17024_5h2And17203 : Int
  worldwide17073 : Int
  stateAdjustedWithout17024_5h2 : Int
  compensationIncludedHereWithout17203 : Nat
  earnedIncludedHereWithout17203 : Nat

def sourceAGI (x : Columns) := x.adjustedDuringResidenceAllSources+x.adjustedWhileAwayArticle9andChapter11
def limited (x : Columns) := notFullYear x.residence

def within : Article "CA:17301.3" := ⟨direct limited sourceAGI⟩
def everywhere : Article "CA:17301.4" := ⟨direct limited Columns.worldwide17072With17024_5h2And17203⟩
def allTaxable : Article "CA:17301.5" := ⟨direct limited Columns.worldwide17073⟩
def agiLimit : Article "CA:17306" := ⟨direct limited Columns.stateAdjustedWithout17024_5h2⟩

inductive RetirementCost where
  | retirement219 | medicalOrPlan (employee401c1 : Bool) | other

def covered : RetirementCost → Bool
  | .retirement219 => true | .medicalOrPlan e => e | .other => false

def earningsLimit : Article "CA:17307" :=
  ⟨direct (fun p : Columns × RetirementCost => limited p.1 && covered p.2)
    (fun p => (p.1.compensationIncludedHereWithout17203,p.1.earnedIncludedHereWithout17203))⟩

-- Form 540NR Part IV lines 3-4 for allowed standard or itemized.
def shareOf (deduction ca total : Int) := portion deduction (share ca total)
def general : Article "CA:17304" :=
  ⟨direct (fun p : Columns × Nat => limited p.1)
    (fun p => shareOf p.2 (sourceAGI p.1) p.1.worldwide17072With17024_5h2And17203)⟩

theorem passed_to_return (s : Source) (a d w i m t : Int) :
    (allocate (.nonresident s) a d w i m t).deduction = shareOf d s.agi a ∧
    (allocate (.partYear s) a d w i m t).deduction = shareOf d s.agi a := ⟨rfl,rfl⟩

-- Line 19a. Use the AGI ratio BEFORE alimony, retain full
-- precision in the product and round the resulting dollars.
def ratable (payment : Nat) (ca total : Int) :=
  if total ≤ 0 then none else
    some (min payment (nearest (payment * max ca 0) total).toNat)

structure Paid where
  place : Residence
  document : Alimony.Instrument
  onDate : Date
  deductibleUnder2015 : Nat
  beforeCA : Int
  beforeWorld : Int

def onAlimony : Article "CA:17302" :=
  ⟨direct (fun p : Paid => notFullYear p.place && Alimony.old p.document true p.onDate)
    (fun p => ratable p.deductibleUnder2015 p.beforeCA p.beforeWorld)⟩

theorem none_or_capped (p : Nat) (ca total : Int) :
    ((ratable p ca total).isNone = true ↔ total ≤ 0) ∧
    ∀ x, ratable p ca total = some x → x ≤ p := by
  unfold ratable; split <;> simp_all
  exact Nat.min_le_left ..

-- Require the caller to choose the form explicitly if the
-- answers differ. The comparison on the whole-year amount reads
-- §17302 in isolation and does not resolve §17041(i), §17301
-- and applicable regulations. It is not an alternative election.
structure SupportCase where
  withoutSupport : Personal.Input
  obligation : Alimony.Support
  residentPeriod : Option (Date × Date)
  sourceAmountsExcludeSupport : Bool
  follow540NRColumnE : Bool
  deriving Repr, ToJson, FromJson

def reallocate : Residence → Nat → Residence
  | .nonresident src, n => .nonresident {src with agi := src.agi-n}
  | .partYear src, n => .partYear {src with agi := src.agi-n}
  | .resident,_ => .resident

def refile (x : Personal.Input) (support : Alimony.Both) (sourced : Nat) :=
  let c := x.base.california
  let state := {c with residence := reallocate c.residence sourced,
                       adjustments := Personal.supportAdjustment c.adjustments support.stateDifference}
  let h := {x.base.household with otherIncome := support.federal.change}
  Personal.calculate {x with base := {x.base with household := h,california := state}}

structure AllocationTrace where
  treatment : Alimony.Both
  sourceBefore : Int
  yearBefore : Int
  whileResident : Nat
  whileNotResident : Nat
  columnE : Nat
  uniformRatioOnAll : Nat
  hypotheticalUniformStateTax : Int
  owner : Personal.Output
  deriving Repr, ToJson

def apportioned (q : SupportCase) : Except String AllocationTrace := do
  let x := q.withoutSupport
  let c := x.base.california
  let h := x.base.household
  let dates : OptionSource.Facts := ⟨q.residentPeriod,⟨0,0⟩,false⟩
  let s := q.obligation
  if !s.payer || !q.sourceAmountsExcludeSupport || !OptionSource.validRange c.residence dates ||
    x.alimony.isSome || h.otherIncome != 0 || h.socialSecurity != 0 ||
    h.iraContributions != 0 || h.studentLoanInterest != 0 || x.option.isSome ||
    c.adjustments.otherAdditions != 0 || c.adjustments.otherSubtractions != 0 then
    throw "Review resident period, payer, double entry, sourcing and competing AGI limits"
  let base ← Personal.calculate x
  let support ← Alimony.calculate s (h.filing == .mfj)
  if support.federal.recovered != 0 || support.california.recovered != 0 then
    throw "Review sourcing of recaptured support separately"
  let ca := base.california.source.agi
  let year := base.california.worldAGI
  let total := support.california.deducted
  let here := ((s.payments.filter (fun p => p.day.valid2025 && OptionSource.inside dates p.day)).map
     (Alimony.taxable s.instrument true)).sum
  let away := total-here
  let some prorated := ratable away ca year | throw "Review nonpositive worldwide AGI"
  let column := here+prorated
  let some uniform := ratable total ca year | throw "Review AGI denominator"
  if column != uniform && !q.follow540NRColumnE then
    throw "Explicitly review and select Schedule CA (540NR) line 19a column E for resident-period payments"
  let form ← refile x support column
  let comparison ← if column == uniform then pure form else refile x support uniform
  return ⟨support,ca,year,here,away,column,uniform,comparison.california.netTax,form⟩

def sample (part : Bool) : SupportCase :=
  let src := Source.mk 40000 0
  let x := Cases.baseline
  let loc := if part then Residence.partYear src else Residence.nonresident src
  let dates := if part then some (Date.mk 2025 1 1,Date.mk 2025 4 30) else none
  let input := {x with base := {x.base with california := {x.base.california with residence := loc}}}
  let s : Alimony.Support := {
    instrument := {executed := ⟨2022,12,31⟩,document := .writtenSeparation},
    payments := [{day := ⟨2025,2,1⟩,cash := 4000},{day := ⟨2025,11,1⟩,cash := 6000}],
    payer := true, ceasedOnDeathOrPayeeRemarriage := false,
    verifiedCompleteHistoryTinNoTrustOrOtherInstruments := true}
  ⟨input,s,dates,true,true⟩

theorem column_difference :
    (ratable 6000 40000 100000).map (·+4000) = some 6400 ∧
    ratable 10000 40000 100000 = some 4000 := by decide +kernel

end TaxLaw.Sourced
