import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalStartupGains
import TaxLaw.CheckFederalSenior

namespace TaxLaw.CheckFederalStockExclusion
open Lean StatutoryCheck

open California (Date)
open CheckFederalStartupGains
open CheckFederalSenior (Profile profileOK married joint)
open CheckFederalIssuer (Issuance)

inductive Holder where
  | corporation
  | individual (filer : Profile)
  | noncorporateEntity (yearFirst yearLast : Date)
  deriving Repr, ToJson, FromJson

def Holder.taxYear : Holder → Option (Date × Date)
  | .individual p => if profileOK p then some (p.household.firstDay,p.household.lastDay) else none
  | .noncorporateEntity a b => if a.valid2025 && b.valid && b.stamp ≥ a.stamp &&
      civilDay b-civilDay a < 371 && b.year ≤ 2026 then some (a,b) else none
  | .corporation => none

def Holder.separate : Holder → Bool
  | .individual p => married p && !joint p
  | _ => false

def Holder.jointReturn : Holder → Bool
  | .individual p => joint p
  | _ => false

-- One return, one underlying issuer, including pass-through sales.
structure Year where
  taxpayer : Holder
  lots : List Lot
  aggregatePriorUseHalfCents : Nat
  documentedAllocationHalfCents : Option Rates
  deriving Repr, ToJson, FromJson

def limit (s : Year) (b : Nat) :=
  let nominal := if s.taxpayer.separate then 1000000000 else 2000000000
  max (nominal-s.aggregatePriorUseHalfCents) (20*b)

def limitDue (s : Year) (b : Nat) :=
  let used := s.aggregatePriorUseHalfCents
  let dollars := if s.taxpayer.separate then 5000000 else 10000000
  if used+2*(10*b) ≥ 200*dollars then 2*(10*b) else 200*dollars-used

theorem greater_limb (s : Year) (b : Nat) : limit s b = limitDue s b := by
  simp only [limit,limitDue]
  split <;> split <;> omega

def bounded (a available : Rates) : Prop :=
  a.full ≤ available.full ∧ a.threeQuarters ≤ available.threeQuarters ∧
    a.zone ≤ available.zone ∧ a.half ≤ available.half

-- The statute gives one ceiling for the issuer. Without an actual
-- allocation, return a result only if the rate split is unique.
def allocate (user : Option Rates) (limit : Nat) (a : Rates) : Option Rates :=
  let n := min limit a.total
  match user with
  | some r => if r.half ≤ a.half && r.zone ≤ a.zone && r.threeQuarters ≤ a.threeQuarters &&
                 r.full ≤ a.full && r.total == n then some r else none
  | none =>
    let clip : Rates := ⟨min n a.half,min n a.zone,min n a.threeQuarters,min n a.full⟩
    if clip.total == n then some clip else none

noncomputable def amountsTaken (user : Option Rates) (maximum : Nat) (a : Rates) : Option Rates := by
  classical
  let n := min a.total maximum
  exact match user with
  | some r => if r.total = n ∧ bounded r a then some r else none
  | none => if n = a.total then some a else if n = 0 then some {} else
    if a.half = a.total then some {half := n} else
    if a.zone = a.total then some {zone := n} else
    if a.threeQuarters = a.total then some {threeQuarters := n} else
    if a.full = a.total then some {full := n} else none

theorem one_ceiling (u : Option Rates) (b : Nat) (a : Rates) :
    allocate u b a = amountsTaken u b a := by
  classical
  cases u with
  | some r =>
    simp [allocate,amountsTaken,bounded,Nat.min_comm]
    grind
  | none =>
    rcases a with ⟨w,x,y,z⟩
    simp only [allocate,amountsTaken,Rates.total,beq_iff_eq,Nat.min_comm b]
    grind (splits := 20)

structure Annual where
  limitHalfCents : Nat
  gainTakenHalfCents : Rates
  useForEachSpouseOrTaxpayerQuarterCents : Nat
  excluded200ths : Nat
  taxable28Rate200ths : Nat
  outsideExclusionHalfCents : Nat
  amtPreference20000ths : Nat
  deriving Repr, DecidableEq, ToJson

def assessment (joint : Bool) (maximum totalCents : Nat) (r : Rates) : Annual :=
  let reduced := 50*r.half+60*r.zone+75*r.threeQuarters
  let excluded := reduced+100*r.full
  let n := r.total
  ⟨maximum,r,if joint then n else 2*n,excluded,100*n-excluded,2*totalCents-n,7*reduced⟩

def assessmentDue (two : Bool) (ceiling gross : Nat) (r : Rates) : Annual :=
  let n := r.total
  let taxable := r.threeQuarters*25 + r.zone*40 + r.half*50
  let excluded := 100*n-taxable
  ⟨ceiling,r,(2*n)/(if two then 2 else 1),excluded,taxable,gross*2-n,(excluded-100*r.full)*7⟩

theorem preference_and_taxable (j : Bool) (maximum gross : Nat) (r : Rates) :
    assessment j maximum gross r = assessmentDue j maximum gross r := by
  cases j <;> simp [assessment,assessmentDue,Rates.total] <;> omega

inductive Facts where
  | issue (record : Issuance) (through : Date)
  | sale (year : Year)
  deriving Repr, ToJson, FromJson

inductive Result where
  | issueReview (sizeCapCents twoYearRedemptionEndExclusive : Nat) (passesOnRecord : Bool)
  | exclusion (annual : Annual)
  deriving Repr, DecidableEq, ToJson

def records := "Reconcile the 2025 return, ownership, dates, basis and transfer amounts"
def periods := "Supply the issuer, redemption and activity history and resolve substantially all for mixed periods"
def ceiling := "Specify this issuer's eligible gain taken at each rate within the single annual cap"

def complete (s : Year) :=
  s.taxpayer.taxYear.any fun p => s.lots.all (lotOK p.1 p.2)

def mayClaim (s : Year) :=
  s.lots.any (fun t => mature t.stock t.sold && offsetPermitted t.stock &&
    CheckFederalShareHistory.path t.stock && available t > 0)

def results (s : Year) : Outcome Result :=
  match aggregate s.lots with
  | none => .needs periods
  | some c =>
    let lim := limit s c.adjustedOriginalCents
    match allocate s.documentedAllocationHalfCents lim c.gain with
    | none => .needs ceiling
    | some r => .ordinary (.exclusion (assessment s.taxpayer.jointReturn lim c.totalRecognizedCents r))

def proceedsLaw (s : Year) (y : Outcome Result) : Prop :=
  let table := (s.lots.mapM required).map sums
  (table = none ∧ y = .needs periods) ∨ ∃ c, table = some c ∧
    let cap := limitDue s c.adjustedOriginalCents
    let due := amountsTaken s.documentedAllocationHalfCents cap c.gain
    (due = none ∧ y = .needs ceiling) ∨ ∃ r, due = some r ∧
      y = .ordinary (.exclusion (assessmentDue s.taxpayer.jointReturn cap c.totalRecognizedCents r))

theorem proceeds_exact (s : Year) (y : Outcome Result) : results s = y ↔ proceedsLaw s y := by
  simp only [results,proceedsLaw,← annual_aggregation,← greater_limb,← one_ceiling,← preference_and_taxable]
  cases h : aggregate s.lots <;> simp [eq_comm]
  rename_i c
  cases allocate s.documentedAllocationHalfCents (limit s c.adjustedOriginalCents) c.gain <;> simp [eq_comm]

def corporate : Holder → Bool | .corporation => true | _ => false

def run : Facts → Outcome Result
  | .issue q d => if !d.valid2025 then .needs records else
    match CheckFederalIssuer.test q d with
    | none => .needs periods
    | some bool => .special (.issueReview (100*QSBS.assetsLimit q.corporation.date) (q.corporation.date.stamp+20000) bool)
  | .sale s => if corporate s.taxpayer then .outside
    else if !complete s then .needs records
    else if !mayClaim s then .outside else results s

def law : Facts → Outcome Result → Prop
  | .issue q d,y => if d.valid2025 then
      let qsb := CheckFederalIssuer.eligibility q d
      let cap := if q.corporation.date.stamp > 20250704 then 7500000000 else 5000000000
      (qsb = none ∧ y = .needs periods) ∨
        ∃ b, qsb = some b ∧ y = .special (.issueReview cap (20000+q.corporation.date.stamp) b)
    else y = .needs records
  | .sale s,y =>
      (s.taxpayer = .corporation ∧ y = .outside) ∨
      (s.taxpayer ≠ .corporation ∧
        (complete s = false ∧ y = .needs records ∨
         complete s = true ∧
          ((mayClaim s = false ∧ y = .outside) ∨ (mayClaim s = true ∧ proceedsLaw s y))))

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ law x y := by
  cases x with
  | sale s =>
    have c : corporate s.taxpayer = true ↔ s.taxpayer = .corporation := by cases s.taxpayer <;> simp [corporate]
    simp only [run,law,c,← proceeds_exact]
    grind
  | issue q d =>
    have c : (if q.corporation.date.stamp > 20250704 then 7500000000 else 5000000000)
        = 100*QSBS.assetsLimit q.corporation.date := by unfold QSBS.assetsLimit; grind
    simp only [run,law,c,← CheckFederalIssuer.qualification,Nat.add_comm 20000]
    cases d.valid2025 <;> cases CheckFederalIssuer.test q d <;> simp [eq_comm]

def founders := Year.mk (.individual CheckFederalSenior.couple) [founder] 120000000 none

theorem prior_use_and_unknown_split :
    run (.sale founders) = .ordinary
      (.exclusion ⟨1880000000,⟨0,0,0,1880000000⟩,1880000000,188000000000,0,640000000,0⟩) ∧
    allocate none 100 ⟨80,0,0,40⟩ = none ∧
    allocate (some ⟨60,0,0,40⟩) 100 ⟨80,0,0,40⟩ = some ⟨60,0,0,40⟩ ∧
    (assessment true 100 100 ⟨0,100,0,0⟩).taxable28Rate200ths = 4000 := by decide +kernel

def exclude := rule law run agrees (.sale founders)

end TaxLaw.CheckFederalStockExclusion
