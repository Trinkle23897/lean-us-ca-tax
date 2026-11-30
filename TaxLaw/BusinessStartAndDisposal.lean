import TaxLaw.CompanyOrganizingCosts
namespace TaxLaw.CompanyGroupLaw
open Lean
open California (Date)

inductive PurposeBeforeOpening where
   | considerCreationOrAcquisition | createActiveBusiness
   | anticipationForProfitAndIncome | other
   deriving DecidableEq,ToJson,FromJson,Repr
structure StartItem where
   purpose : PurposeBeforeOpening
   incurredBeforeOperations : Bool
   currentlyDeductibleInSameBusiness : Bool
   allowableInterest : Bool
   allowableTax : Bool
   allowableResearch : Bool
   domestic174A : Bool
   dollars : Nat
   deriving ToJson,FromJson,Repr

/-- Supply interest, tax and research under §§163(a),164,174
    federally or §§24344,24345,24365 in California. California
    uses its own specified-date law. -/
def canStart (ca : Bool) (x : StartItem) :=
    x.currentlyDeductibleInSameBusiness && !x.allowableInterest && !x.allowableTax &&
    !x.allowableResearch && (ca || !x.domestic174A) &&
    match x.purpose with
    | .considerCreationOrAcquisition | .createActiveBusiness => true
    | .anticipationForProfitAndIncome => x.incurredBeforeOperations
    | .other => false

theorem expense_before_operating (s : Bool) (x : StartItem) (v : Bool) :
    some (canStart s x)=some v ↔
    (v ↔ (x.purpose=.considerCreationOrAcquisition ∨ x.purpose=.createActiveBusiness ∨
      (x.purpose=.anticipationForProfitAndIncome ∧ x.incurredBeforeOperations)) ∧
       x.currentlyDeductibleInSameBusiness ∧ ¬(x.allowableInterest ∨ x.allowableTax ∨
         x.allowableResearch ∨ (¬s ∧ x.domestic174A))) := by
   rw [Option.some.injEq,Bool.eq_iff_iff];cases k : x.purpose <;> simp [canStart,k] <;> grind

/-- Calendar-year active business. Inputs resolve any deemed election,
    other-law overrides and the exact statutory loss limitation,
    in units of 1/180 dollar under §165 or state §24347.
    The end month is the last amortizable month, after disposition
    conventions. Later years after a disposition are outside scope. -/
structure StartupFacts where
   pool : List StartItem
   regulatoryStart : Date
   acquiredActive : Option Date
   year : Nat
   timelyWithExtensionsAndRetained : Bool
   finalMonthAtCompleteDisposal : Option Nat
   allowedUnderLossRule180ths : Nat
   deriving Repr,ToJson,FromJson

def startMonth (x : StartupFacts) := x.acquiredActive.getD x.regulatoryStart

def startupPool (ca : Bool) (x : StartupFacts) : PoolYear :=
   let start := startMonth x
   let preceding := (x.year-start.year)*12
   ⟨((x.pool.filter (canStart ca)).map StartItem.dollars).sum,
     !ca && start.year==2010,180,preceding+1-start.month,
     preceding+1+x.finalMonthAtCompleteDisposal.getD 12-start.month⟩

def timelyBusiness (s : Bool) (x : StartupFacts) :=
   let d := startMonth x
   let last := x.finalMonthAtCompleteDisposal.getD 12
   d.valid && d.year≥2005 && d.year≤x.year && x.year≤2025 &&
      (!s || d.year==2025) && last≤12 && (d.year<x.year || d.month≤last)

structure StartupResult where
   eligiblePool : Nat
   electionMade : Bool
   thisPeriod : Option ExpenseYear
   extraLoss180ths : Nat
   deriving DecidableEq,Repr,ToJson

def beginTrade (s : Bool) (x : StartupFacts) : Option StartupResult :=
   if !timelyBusiness s x then none else
   let p := startupPool s x
   if !x.timelyWithExtensionsAndRetained then some ⟨p.cost,false,none,0⟩ else
   let y := poolForPeriod p
   let loss := if x.finalMonthAtCompleteDisposal.isSome && p.monthsAtYearEnd<180 then
       min y.remainingNumerator x.allowedUnderLossRule180ths else 0
   some ⟨p.cost,true,some y,loss⟩

theorem startup_or_disposal (s : Bool) (x : StartupFacts) (v : StartupResult) :
   let p := startupPool s x
   let y := poolForPeriod p
   beginTrade s x=some v ↔ timelyBusiness s x ∧
   ((¬x.timelyWithExtensionsAndRetained ∧ v=⟨p.cost,false,none,0⟩) ∨
    (x.timelyWithExtensionsAndRetained ∧ v=⟨p.cost,true,some y,
      if x.finalMonthAtCompleteDisposal=none ∨ 180≤p.monthsAtYearEnd then 0
      else min x.allowedUnderLossRule180ths y.remainingNumerator⟩)) := by
    cases h : x.finalMonthAtCompleteDisposal <;> simp [beginTrade,h,Nat.min_comm] <;> grind

theorem bounded_disposal_loss (s : Bool) (x : StartupFacts) (v : StartupResult)
   (h : beginTrade s x=some v) (elected : v.electionMade) :
   let p := startupPool s x
   elapsedRecovery p p.monthsBefore+(poolForPeriod p).yearlyNumerator+v.extraLoss180ths
       ≤ v.eligiblePool*180 := by
    let p := startupPool s x
    have order : p.monthsBefore≤p.monthsAtYearEnd := by simp [p,startupPool];omega
    have total := all_periods_conserve_cost p order
    have months : p.monthsElected=180 := rfl
    rw [months] at total
    obtain ⟨_,⟨_,rfl⟩|⟨_,rfl⟩⟩ := (startup_or_disposal ..).mp h
    · cases elected
    · dsimp only [p] at total
      dsimp only
      split <;> omega

def boughtInJuly (final : Option Nat) : StartupFacts :=
   ⟨[⟨.considerCreationOrAcquisition,true,true,false,false,false,false,52500⟩,
     ⟨.createActiveBusiness,true,true,true,false,false,false,2100⟩],
     ⟨2025,1,1⟩,some ⟨2025,7,7⟩,2025,true,final,25000*180⟩
end TaxLaw.CompanyGroupLaw
