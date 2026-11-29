import TaxLaw.CompanyContact
namespace TaxLaw.CorpContact
open Lean
open California Enterprise Franchise

def called (m : Military) : Prop :=
  m.soleOwnerActiveDeploymentUnderCombatOrDomesticDefenseOrder ∧
    ¬m.trainingOrProcessingOnly ∧ ¬m.permanentStationChange

theorem deployment_rule (m : Military) (year : Nat) :
    deployment year m ↔ 2020 ≤ year ∧ year < 2030 ∧ called m ∧
    m.totalCAIncome ≤ 250000 ∧ (m.net24341 < 0 ∨ m.stopped) := by
  simp [deployment,called,and_assoc]

def mayDefineCessation (taxYear : Nat) := taxYear ≥ 2020 && taxYear < 2030

theorem military_expiry (m : Military) (year : Nat) (ends : 2030 ≤ year) :
    mayDefineCessation year = false ∧ deployment year m = false := by
  simp [mayDefineCessation,deployment,Nat.not_lt.mpr ends]

def mining : FormedFor → Prop
  | .ordinary => False
  | .gold noExtractionSince1950 => noExtractionSince1950
  | .quicksilver noExtractionSince1971 months => noExtractionSince1971 ∨ months ≥ 24

theorem reduced_mining (f : FormedFor) : minor f ↔ mining f := by cases f <;> simp [minor,mining]

def present (a : Corp.Activities) (doing : Bool) := a.incorporatedHere || a.qualifiedHere || doing

def excused (a : Corp.Activities) (s : Special) : Bool :=
  Corp.shortYear a || s.otherwiseExempt || s.creditUnion ||
  s.oldDomesticDissolutionBeforeYearNeverResumed ||
  s.coopPost1993FirstCertifiedTaxableYear.any (fun first => first ≤ 2025 && 2025 < first+5) ||
  s.military.any (deployment 2025) ||
  (Corp.firstYear a && !s.excludedFromFirstYearUnderF2)

theorem short_does_not_count (a : Corp.Activities) (used : Nat) :
    let consumed := if Corp.shortYear a then used else used+1
    consumed = used ↔ a.daysInYear ≤ 15 ∧ a.noBusinessDuringShortYear := by
  simp [Corp.shortYear]

theorem waiver_grounds (a : Corp.Activities) (s : Special) :
    excused a s ↔ (a.daysInYear ≤ 15 ∧ a.noBusinessDuringShortYear) ∨
      s.otherwiseExempt ∨ s.creditUnion ∨ s.oldDomesticDissolutionBeforeYearNeverResumed ∨
      (∃ first, s.coopPost1993FirstCertifiedTaxableYear = some first ∧ 2021 ≤ first ∧ first ≤ 2025) ∨
      (∃ m, s.military = some m ∧ called m ∧ m.totalCAIncome ≤ 250000 ∧
        (m.net24341 < 0 ∨ m.stopped)) ∨
      ((a.incorporatedHere ∨ a.qualifiedHere) ∧ a.firstTaxableYearAfterSOS ∧
        ¬a.reorganizedSolelyToAvoid ∧ ¬s.excludedFromFirstYearUnderF2) := by
  have ht (t : Nat) : (t ≤ 2025 ∧ 2025 < t+5) ↔ (2021 ≤ t ∧ t ≤ 2025) := by omega
  cases h : s.coopPost1993FirstCertifiedTaxableYear <;> cases g : s.military <;>
    simp [excused,Corp.shortYear,Corp.firstYear,h,g,deployment_rule,or_assoc,and_assoc,ht]

theorem franchise_minimum (a : Corp.Activities) (d : Bool) (s : Special) :
    let charge := floor2025 a d s
    (charge = 0 ↔ ¬present a d ∨ excused a s) ∧
    (charge = 25 ↔ present a d ∧ ¬excused a s ∧ a.incorporatedHere ∧ mining s.businessWhenFormed) ∧
    (charge = 800 ↔ present a d ∧ ¬excused a s ∧ ¬(a.incorporatedHere ∧ mining s.businessWhenFormed)) := by
  have eq : floor2025 a d s = if !present a d || excused a s then 0
    else if a.incorporatedHere && minor s.businessWhenFormed then 25 else 800 := by
      simp only [floor2025,present,excused,Bool.or_assoc]
  rw [eq,← reduced_mining]
  simp; grind

theorem begins_ends (inc qual trade end23331 cessation : Nat) :
    term [inc,qual,trade] (some end23331) (some cessation) =
      (some (min inc (min qual trade)),some (max end23331 cessation)) := by
  simp [term]

inductive Formation where
  | general | lp | llc | llp | charity23703 | ric | reit | remic | qsub
  deriving DecidableEq

def forNewCorp (k : Formation) (subsidiary under1999 : Bool) :=
  k == .general && !(under1999 && subsidiary)

theorem new_exclusions (k : Formation) (sub old : Bool) :
    forNewCorp k sub old ↔ k = .general ∧ (old = false ∨ sub = false) := by
  simp [forNewCorp]

structure Receipts where
  business : Nat
  nonbusiness : Nat
  returnsAndAllowances : Nat

-- State-reportable receipts of each §25105 member before reductions.
def groupNet (returns : List Receipts) : Int :=
  (returns.map fun r => (r.business:Int) + r.nonbusiness - r.returnsAndAllowances).sum

theorem every_member (r : Receipts) (group : List Receipts) :
    groupNet (r::group) = r.business+r.nonbusiness-r.returnsAndAllowances+groupNet group := by
  simp [groupNet]

structure OldFormation where
  incorporatedAndSecondYearIn1999 : Bool
  domesticOrQualified : Bool
  earlierTrade : Bool
  avoidanceOnly : Bool
  subsidiary : Bool
  form : Formation
  reasonableEstimate : Nat
  group : List Receipts
  originalDue : Date

def oldRule (x : OldFormation) :=
  let e := x.domesticOrQualified && !x.earlierTrade && !x.avoidanceOnly &&
    forNewCorp x.form x.subsidiary true
  (topUp1999 x.incorporatedAndSecondYearIn1999 e x.reasonableEstimate (groupNet x.group).toNat).map
    fun (n,t) => (n,t,if t = 0 then none else some x.originalDue)

theorem second_year (x : OldFormation) :
    let qualifies := x.incorporatedAndSecondYearIn1999 ∧ x.domesticOrQualified ∧
      ¬x.earlierTrade ∧ ¬x.avoidanceOnly ∧ x.form = .general ∧ ¬x.subsidiary ∧
      x.reasonableEstimate ≤ 1000000
    (oldRule x = none ↔ ¬qualifies) ∧
    (qualifies → oldRule x = if 1000000 < groupNet x.group
      then some (500,300,some x.originalDue) else some (500,0,none)) := by
  unfold oldRule topUp1999
  simp [forNewCorp,and_assoc]
  grind

theorem ten_percent (old next : Nat) :
    minimumRule (.increase old next) = .lawfulAnnualIncrease true ↔ 10*next ≤ 11*old := by
  simp [minimumRule]
end TaxLaw.CorpContact
