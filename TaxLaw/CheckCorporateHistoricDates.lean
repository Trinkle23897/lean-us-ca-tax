import TaxLaw.CheckCorporateFilmCarryDates
import TaxLaw.CaliforniaRestoration

namespace TaxLaw.CheckCorporate.HistoricDates
open Lean StatutoryCheck StateCreditLaw
open California (Date)

/-- Evidence for the original 2025 appropriation and a completed project.
Review of a later failure to occupy is distinct from qualification based
on an intention to own and occupy a residence within two years. -/
structure Residence where
  under163h4 : Bool
  willOwnAndOccupyAsPrincipalWithinTwoYears : Bool
  modified86Dollars : Int
  taxPeriodsSinceOtherHomeCredit : Option Nat
  ctcacAndOHPFoundRestorationIntegrityAndPublicBenefit : Bool
  completion : Date
  reliesOnSixtyMonthPhasedRule : Bool
  deriving Repr, ToJson, FromJson

structure Project where
  taxYearStart : Date
  taxYearEnd : Date
  firstPlaced : Date
  ctcacFinalAllocationDollars : Nat
  stateLocation : Bool
  historicStructureAndRegisterListing : Bool
  workStarted : Date
  latestAuthorizedStart : Date
  receivedCostCertification : Bool
  licensedCPA : Bool
  qualifiedExpensesDollars : Nat
  bonusSites : List BonusSite
  home : Option Residence
  availableTaxDollars : Nat
  deriving Repr, ToJson, FromJson

def samePeriod (p : Project) (x : Date) :=
  p.taxYearStart.stamp ≤ x.stamp && x.stamp ≤ p.taxYearEnd.stamp

def evidence (p : Project) :=
  salesYear p.taxYearStart && p.taxYearEnd.valid && p.taxYearStart.stamp ≤ p.taxYearEnd.stamp &&
  p.firstPlaced.valid && p.workStarted.valid && p.latestAuthorizedStart.valid &&
  (p.ctcacFinalAllocationDollars == 0 || 25000 < p.qualifiedExpensesDollars) &&
  p.home.all (fun h => h.completion.valid && samePeriod p h.completion == samePeriod p p.firstPlaced)

def homeOK (h : Residence) :=
  h.under163h4 && h.willOwnAndOccupyAsPrincipalWithinTwoYears && h.modified86Dollars ≤ 200000 &&
  h.taxPeriodsSinceOtherHomeCredit.all (10 ≤ ·) &&
  h.ctcacAndOHPFoundRestorationIntegrityAndPublicBenefit && !h.reliesOnSixtyMonthPhasedRule

def ResidenceTerms (h : Residence) :=
  h.ctcacAndOHPFoundRestorationIntegrityAndPublicBenefit ∧ h.under163h4 ∧
    h.modified86Dollars ≤ 200000 ∧ h.willOwnAndOccupyAsPrincipalWithinTwoYears ∧
    ¬h.reliesOnSixtyMonthPhasedRule ∧ ∀ t, h.taxPeriodsSinceOtherHomeCredit = some t → t ≥ 10

theorem home_terms (h : Residence) : homeOK h ↔ ResidenceTerms h := by
  cases k : h.taxPeriodsSinceOtherHomeCredit <;> simp [homeOK,ResidenceTerms,k] <;> grind

def claimed (p : Project) :=
  samePeriod p p.firstPlaced && p.stateLocation && p.historicStructureAndRegisterListing &&
  p.workStarted.stamp ≤ p.latestAuthorizedStart.stamp && p.ctcacFinalAllocationDollars > 0 &&
  p.receivedCostCertification && (p.qualifiedExpensesDollars ≤ 250000 || p.licensedCPA) && p.home.all homeOK

def ServiceYear (p : Project) :=
  p.firstPlaced.stamp ≤ p.taxYearEnd.stamp ∧ p.taxYearStart.stamp ≤ p.firstPlaced.stamp ∧
  p.ctcacFinalAllocationDollars > 0 ∧ p.receivedCostCertification ∧
  (250000 < p.qualifiedExpensesDollars → p.licensedCPA) ∧ p.stateLocation ∧
  p.historicStructureAndRegisterListing ∧ p.workStarted.stamp ≤ p.latestAuthorizedStart.stamp ∧
  (∀ h, p.home = some h → ResidenceTerms h)

theorem placement (p : Project) : claimed p ↔ ServiceYear p := by
  cases e : p.home <;> simp [claimed,samePeriod,ServiceYear,e,←home_terms] <;> grind

def Boost : BonusSite → Prop
  | .ordinary => False
  | .denserMixedTransit d => 2*d ≤ 5280
  | .designatedSurplus | .lowIncomeHousing | .census | .baseReuse => True

theorem enhanced (b : BonusSite) : enhancedRate b ↔ Boost b := by
  cases b <;> simp [enhancedRate,Boost]
  omega

/-- The minimum applies to the actual residential entitlement before rounding. -/
def earned (p : Project) :=
  let divisor := if p.bonusSites.any enhancedRate then 4 else 5
  let n := min p.ctcacFinalAllocationDollars (DRD.ratio 1 divisor p.qualifiedExpensesDollars)
  if !claimed p then 0 else if p.home.isNone then n
  else if p.qualifiedExpensesDollars < 5000*divisor || n < 5000 then 0 else min n 25000

def Award (p : Project) (a : Nat) :=
  (¬ServiceYear p ∧ a = 0) ∨
  (ServiceYear p ∧ ∃ rate : Nat,
    ((rate = 25 ∧ ∃ t ∈ p.bonusSites, Boost t) ∨ (rate = 20 ∧ ¬∃ t ∈ p.bonusSites, Boost t)) ∧
    let raw := rate*p.qualifiedExpensesDollars
    let v := min p.ctcacFinalAllocationDollars ((raw + 50)/100)
    if p.home.isSome then
      a = if raw < 500000 ∨ p.ctcacFinalAllocationDollars < 5000 then 0 else min 25000 v
    else a = v)

theorem percentage (p : Project) (a : Nat) : earned p = a ↔ Award p a := by
  have plus : p.bonusSites.any enhancedRate ↔ ∃ t ∈ p.bonusSites, Boost t := by
    simp [←enhanced]
  simp only [Award,←plus,←placement]
  by_cases h : claimed p <;> by_cases b : p.bonusSites.any enhancedRate <;> cases k : p.home <;>
    simp [earned,DRD.ratio,h,b,k] <;> grind

structure Credit where
  allowedAndBasisReductionDollars : Nat
  creditedExpensesNondeductible : Bool
  mayReduceTaxBelowTentativeMinimum : Bool
  current : Posting
  forfeitedToUnallocatedPoolDollars : Nat
  deriving Repr, ToJson, DecidableEq

def first (p : Project) :=
  let n := earned p
  Credit.mk n (n > 0) true (post (Incentives.grant n (some 8)) p.availableTaxDollars 0)
    (if p.latestAuthorizedStart.stamp < p.workStarted.stamp then p.ctcacFinalAllocationDollars else 0)

def Credited (p : Project) (v : Credit) :=
  Award p v.allowedAndBasisReductionDollars ∧
  (v.creditedExpensesNondeductible ↔ 0 < v.allowedAndBasisReductionDollars) ∧
  v.mayReduceTaxBelowTentativeMinimum ∧
  FilmDates.Posts v.allowedAndBasisReductionDollars p.availableTaxDollars 8 0 v.current ∧
  v.forfeitedToUnallocatedPoolDollars =
    (if p.workStarted.stamp ≤ p.latestAuthorizedStart.stamp then 0 else p.ctcacFinalAllocationDollars)

theorem basis_and_capacity (p : Project) (v : Credit) : first p = v ↔ Credited p v := by
  cases v
  simp [first,Credited,←percentage,←FilmDates.post_balance]
  grind

structure Waiting where
  applicationDate : Date
  dayMadeAvailable : Date
  expensesDollars : Nat
  creditsAlreadyAllocatedDollars : Nat
  rankAmongEligibleUnfundedAffordableHousing : Option Nat
  unusedHomeSetAsideDollars : Nat
  unusedSmallerNonhomeSetAsideDollars : Nat
  deriving Repr, ToJson, FromJson

def opening : Date := ⟨2025,7,1⟩
def poolOK (w : Waiting) :=
  w.applicationDate.valid && w.dayMadeAvailable.valid &&
  w.unusedHomeSetAsideDollars ≤ 2000000 && w.unusedSmallerNonhomeSetAsideDollars ≤ 8000000

def next (w : Waiting) :=
  w.applicationDate.year == 2025 && w.applicationDate.stamp ≤ w.dayMadeAvailable.stamp &&
    w.creditsAlreadyAllocatedDollars == 0 && w.rankAmongEligibleUnfundedAffordableHousing == some 1 &&
    1000000 ≤ w.expensesDollars

def timely (w : Waiting) :=
  opening.stamp ≤ w.dayMadeAvailable.stamp && civilDay w.dayMadeAvailable ≤ civilDay opening+90

def Transfer (w : Waiting) (n : Nat) (eligible onTime : Bool) :=
  n = w.unusedHomeSetAsideDollars + w.unusedSmallerNonhomeSetAsideDollars ∧
  (eligible ↔ w.applicationDate.year = 2025 ∧ w.applicationDate.stamp ≤ w.dayMadeAvailable.stamp ∧
    w.expensesDollars ≥ 1000000 ∧ w.rankAmongEligibleUnfundedAffordableHousing = some 1 ∧
    w.creditsAlreadyAllocatedDollars = 0) ∧
  (onTime ↔ opening.stamp ≤ w.dayMadeAvailable.stamp ∧ civilDay w.dayMadeAvailable - civilDay opening ≤ 90)

inductive Issue where
  | placed (p : Project)
  | unusedSetAside (w : Waiting)
  | effectivenessReview (start : Date)
  deriving Repr, ToJson, FromJson

inductive Result where
  | firstYear (v : Credit)
  | poolToOpen (dollars : Nat) (projectNext timelyOpening : Bool)
  | laoWithOHPAndCTCACReviewBothCreditsJobsRevenueAndPublicIncentivesGov9795 (due : Date)
  deriving Repr, ToJson, DecidableEq

def gap := "核实税期、初次入用与完工日、开工期、预留池余额。费用至多 25000 美元且已分配的，核对 OHP 的最低费用标准"
def operate : Issue → Outcome Result
  | .placed p => requireFacts (evidence p) gap (.ordinary (.firstYear (first p)))
  | .unusedSetAside w => requireFacts (poolOK w) gap
      (.special (.poolToOpen (w.unusedHomeSetAsideDollars+w.unusedSmallerNonhomeSetAsideDollars) (next w) (timely w)))
  | .effectivenessReview d =>
    requireFacts d.valid gap (assess (20250101 ≤ d.stamp && d.stamp < 20270101) false
      (.laoWithOHPAndCTCACReviewBothCreditsJobsRevenueAndPublicIncentivesGov9795 ⟨2028,7,1⟩))

def Terms (x : Issue) (y : Outcome Result) :=
  match x with
  | .placed p => Supported (evidence p) gap
      (∃ v, Credited p v ∧ y = Outcome.ordinary (Result.firstYear v)) y
  | .unusedSetAside w => Supported (poolOK w) gap
      (∃ n p t, Transfer w n p t ∧ y = Outcome.special (Result.poolToOpen n p t)) y
  | .effectivenessReview d => Supported d.valid gap
      (Determination (20250101 ≤ d.stamp ∧ d.stamp < 20270101) False
        (fun a => a = Result.laoWithOHPAndCTCACReviewBothCreditsJobsRevenueAndPublicIncentivesGov9795 ⟨2028,7,1⟩) y) y

theorem first_program (x : Issue) (y : Outcome Result) : operate x = y ↔ Terms x y := by
  cases x with
  | placed p =>
    apply supported Iff.rfl
    simp [←basis_and_capacity,eq_comm]
  | unusedSetAside w =>
    apply supported Iff.rfl
    constructor
    · intro h
      refine ⟨_,next w,timely w,?_,h.symm⟩
      simp [Transfer,next,timely]
      grind
    · rintro ⟨n,p,t,h,rfl⟩
      simp [Transfer,next,timely] at *
      grind
  | effectivenessReview d =>
    apply supported Iff.rfl
    exact determines (by simp) (by simp) (fun _ => eq_comm) y

def home : Project :=
  ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,⟨2025,10,1⟩,7500,true,true,⟨2025,5,1⟩,⟨2025,7,15⟩,
   true,false,30000,[.denserMixedTransit 2640],some ⟨true,true,200000,none,true,⟨2025,10,1⟩,false⟩,3000⟩
def restored := rule Terms operate first_program (.placed home)

theorem exact_thresholds :
    earned home = 7500 ∧ (first home).current.carried = 4500 ∧
    operate (.placed {home with qualifiedExpensesDollars := 25000}) = .needs gap ∧
    earned {home with bonusSites := [.denserMixedTransit 2641]} = 6000 ∧
    earned {home with qualifiedExpensesDollars := 19999} = 0 ∧
    earned {home with qualifiedExpensesDollars := 250000, ctcacFinalAllocationDollars := 25000} = 25000 ∧
    earned {home with qualifiedExpensesDollars := 250001} = 0 ∧
    next ⟨⟨2025,2,1⟩,⟨2025,7,1⟩,1000000,0,some 1,20000,100000⟩ = true := by
  decide +kernel
end TaxLaw.CheckCorporate.HistoricDates
