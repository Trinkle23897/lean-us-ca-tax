import TaxLaw.OverseasEmployeeTaxes
import TaxLaw.CheckWorksheetSchedule1A
import TaxLaw.CheckFederalInvestment

namespace TaxLaw.CheckForeignResidence
open Lean StatutoryCheck TaxCode.Individual
open TaxCode.Forms.ScheduleD (Inputs)
open CorporateEarningsLaw
open International (HomeCost Return2555 ExclusionElection)

-- The 330-day test and the fraction on Form 2555 use different day counts.
def duration (p : OverseasPeriod) : Prop :=
  (p.citizenOrTreatyEligibleResident = true ∧ p.establishedResidentIncludingWholeTaxYear = true ∧
   (p.submittedForeignNonresidenceStatement = false ∨ p.relievedAsNonresidentThere = false)) ∨
  (p.citizenOrResident = true ∧
   330 + (if barredTravel p then p.blockedFullDays12 else 0) ≤ p.fullForeignDays12)

theorem ordinary_duration (p : OverseasPeriod) (full : p.fullForeignDays12 ≤ 366) :
    Foreign.meets (ordinary911 p) = true ↔ duration p := by
  unfold ordinary911
  split <;> simp_all [duration, bonaFide911, disclaimedResidence, physical911, Foreign.meets] <;> grind

-- Independent whole-dollar version of Form 2555, parts VI to IX.
-- Work in remaining capacity, leaving last year's unused deduction until last.
def instructions (h : HomeCost) : Return2555 :=
  let days := h.worker.qualifyingDays2025
  let income := h.worker.foreignWagesInPeriod
  let cap := h.approvedExpenseLimit29b.getD (International.normal29 days)
  let base := International.base32 days
  let cost := if h.housing.chose then
    min (cap - base) (h.eligiblePaidExpenses - base) else 0
  let line36 := min (Markets.scaled cost h.employerProvided income) h.employerProvided
  let unused := income - line36
  let room := if h.earnings.chose then unused - Foreign.limit days else unused
  let line42 := unused - room
  let selfCost := if income ≤ h.employerProvided then 0 else cost - line36
  let capacity49 := room - selfCost
  let expired := h.oneYearOnlyCarry - capacity49
  ⟨cap, base, cost, line36, line42, line42 + line36 - h.disallowedAboveLineExpense44,
   room - capacity49, h.oneYearOnlyCarry - expired, expired, selfCost - room⟩

theorem form_capacity (h : HomeCost) : International.lines2555 h = instructions h := by
  have cost (paid cap base : Nat) : min paid cap - base = min (cap - base) (paid - base) := by omega
  unfold International.lines2555 instructions
  dsimp only
  rw [cost]
  generalize (if h.housing.chose then _ else 0) = housing
  rw [Nat.min_comm h.employerProvided]
  generalize min (Markets.scaled housing h.employerProvided _) _ = excl
  by_cases emp : h.employerProvided < h.worker.foreignWagesInPeriod <;>
    cases e : h.earnings.chose <;>
    simp only [emp, ← Nat.not_lt, Bool.false_eq_true, ↓reduceIte, not_true_eq_false, not_false_eq_true,
      Return2555.mk.injEq, true_and] <;> omega

-- Line 2c of the foreign earned income worksheet. Only 0/15/20% gains.
-- The retained dividend occupies the available space before the retained gain.
def afterExcess (r : Inputs) (e : Nat) : Inputs :=
  let div := min r.qd r.ti
  {r with ti := r.ti + e, qd := div, ncg0 := min r.ncg0 (r.ti - div)}

theorem preferential_split (r : Inputs) (e : Nat) (he : e ≠ 0) (t : 0 ≤ r.ti)
    (g : 0 ≤ r.ncg0) (d : 0 ≤ r.qd) : Foreign.stacked e r = afterExcess r e := by
  simp only [Foreign.stacked, he, ↓reduceIte, afterExcess, Inputs.mk.injEq, true_and, and_true]
  omega

-- The locality notice gives both rates. Under Notice 2026-25 §4 the
-- greater 2026 limits can be elected for a listed location in 2025.
structure Rate where
  annual : Nat
  dailyCents : Nat
  deriving Repr, ToJson, FromJson

structure Stay where
  days : Nat
  applicable2025 : Rate := ⟨39000,10685⟩
  elected2026 : Option Rate := none
  deriving Repr, ToJson, FromJson

def Stay.limitCents (s : Stay) : Nat :=
  let r := s.elected2026.getD s.applicable2025
  if s.days = 365 then 100*r.annual else r.dailyCents*s.days

def Stay.limit (s : Stay) : Nat :=
  (s.limitCents+50)/100

def Stay.supported (s : Stay) :=
  s.days > 0 && s.applicable2025.annual ≥ 39000 && s.applicable2025.dailyCents ≥ 10685 &&
    s.elected2026.all (fun r =>
      r.annual > s.applicable2025.annual && r.dailyCents ≥ s.applicable2025.dailyCents)

-- Cash received during 2025 for services attributable to 2024.
-- §1.911-3(e)(3) regular year-end payroll meeting the exception goes
-- directly into the serviceYear 2025 payments.
structure Previous where
  days2024 : Nat
  exclusionUsed2024 : Nat
  deriving Repr, ToJson, FromJson

def Previous.limit (p : Previous) := (126500*p.days2024 + 183)/366

inductive FilingElection where
  | continuing | timely | amendsTimelyWithin6511 | originalWithinYear
  | later (markedOnReturn taxDue discoveredByIRS : Bool)
  | permissionGranted | unconfirmed
  deriving Repr, ToJson, FromJson

def electionReady (e : ExclusionElection) :=
  International.ready e && e.lastRevocationYear.all (· < 2025)

def canFile : FilingElection → Bool
  | .later marked owes known => marked && !(owes && known)
  | .unconfirmed => false
  | _ => true

inductive Expenses where
  | none
  | soleServices (business halfSETax : Nat)
  | allocated (toServices44 toHousing44 : Nat)
  deriving Repr, ToJson, FromJson

structure Person where
  period : OverseasPeriod
  foreignNonresidentClaimPending : Bool := false
  payments : List OverseasPay
  housing : List AbroadCosts := []
  -- Housing "chose" also covers claiming the self-employment deduction.
  housingElection : ExclusionElection
  earnedElection : ExclusionElection
  filingElection : FilingElection
  stays : List Stay := []
  excludedGovernmentHousingAllowance : Nat := 0
  carryFrom2024 : Nat := 0
  previous : Option Previous := none
  expenses : Expenses := .none
  deriving Repr, ToJson, FromJson

-- A submitted nonresidence statement with its accuracy still unresolved
-- precludes bona fide residence as of the determination date, §1.911-2(c).
def Person.effectivePeriod (p : Person) :=
  if p.foreignNonresidentClaimPending && p.period.submittedForeignNonresidenceStatement then
    {p.period with establishedResidentIncludingWholeTaxYear := false}
  else p.period

def earnings (p : Person) (year : Nat) (employeeOnly := false) :=
  let restricted := if year = 2024 then true else barredTravel p.period
  ((p.payments.filter (fun v => !employeeOnly || v.source == .employee)).map
    (qualifiedLabor restricted year)).sum

def inputs (p : Person) : HomeCost :=
  let k := p.effectivePeriod
  let d := count911 k
  let cap := if p.stays.isEmpty then International.normal29 d
    else ((p.stays.map Stay.limitCents).sum+50)/100
  let paid := (p.housing.map (permittedExpense (barredTravel p.period))).sum
  let worker := ⟨hasForeignTaxHome k, ordinary911 k, d, earnings p 2025⟩
  ⟨worker, earnings p 2025 true, min cap paid - p.excludedGovernmentHousingAllowance,
   some cap, p.housingElection, p.earnedElection, 0, p.carryFrom2024⟩

theorem allowance_after_limit (paid cap base allowance : Nat) :
    min (min cap paid - allowance) cap - base = min paid cap - base - allowance := by omega

-- All 2024 deferred income here is wages. There is no reallocation of a
-- previous housing amount or of a prior-year deduction in this path.
def deferred (p : Person) : Except String Nat := do
  let pay := earnings p 2024
  if !p.earnedElection.chose || pay == 0 then return 0
  let some old := p.previous | throw "Supply the 2024 qualified days and exclusion already used."
  if pay != earnings p 2024 true || old.days2024 > 366 || old.exclusionUsed2024 > old.limit then
    throw "Recompute the prior service year, including the expenses attributable to the delayed earnings."
  return min pay (old.limit - old.exclusionUsed2024)

structure Amount where
  days : Nat := 0
  waiver : Bool := false
  line27 : Nat := 0
  line33 : Nat := 0
  line36 : Nat := 0
  line42 : Nat := 0
  deferredWages : Nat := 0
  earnings44 : Nat := 0
  housing44 : Nat := 0
  line45 : Nat := 0
  line48 : Nat := 0
  line49 : Nat := 0
  additionalCarryUnder911c : Nat := 0
  carryTo2026 : Nat := 0
  deriving Repr, DecidableEq, ToJson

def Amount.line43 (a : Amount) := a.line36 + a.line42
def Amount.line50 (a : Amount) := a.line48 + a.line49
def Amount.excludedGross (a : Amount) := a.line43 + a.deferredWages

def expenseShares (p : Person) (income : Nat) (r : Return2555) : Nat × Nat :=
  match p.expenses with
  | .none => (0,0)
  | .soleServices costs halfTax => (Markets.scaled (costs + halfTax) r.earnedExcluded income,0)
  | .allocated earned housing => (earned,housing)

def person (form : HomeCost → Return2555) (p : Person) : Except String Amount := do
  if !p.earnedElection.chose && !p.housingElection.chose && p.carryFrom2024 == 0 then return {}
  if p.payments.any (fun v => v.serviceYear > 2025 && v.foreignSourceInEligiblePeriod) then
    throw "Allocate advance receipts once the service year requirements have been established."
  let late ← deferred p
  let k := p.effectivePeriod
  let h := inputs p
  let days := h.worker.qualifyingDays2025
  let ordinary := Foreign.meets (ordinary911 k)
  let escaped := (k.departed.map waiverDays).getD 0
  let income := h.worker.foreignWagesInPeriod
  let claimWages := p.earnedElection.chose && (late > 0 || (days > 0 && income > 0))
  if claimWages && !(electionReady p.earnedElection && canFile p.filingElection) then
    throw "Check the §911(a)(1) election, filing route and consent following revocation."
  if k.citizenOrResident && hasForeignTaxHome k &&
      (!k.verifiedResidencePeriodsAndOverlappingDayCounts ||
       (p.foreignNonresidentClaimPending && !k.submittedForeignNonresidenceStatement) ||
       k.fullForeignDays12 > 366 || k.blockedFullDays12 > k.fullForeignDays12 ||
       k.qualifyingPeriodDays2025IgnoringRestrictions > 365 ||
       k.prohibitedPeriodDays2025 > k.qualifyingPeriodDays2025IgnoringRestrictions ||
       (!ordinary && escaped > 0 && k.qualifyingPeriodDays2025IgnoringRestrictions > escaped)) then
    throw "Check the 12-month window, overlapping periods, restricted travel and departure dates."
  if days == 0 || income == 0 then return {deferredWages := late, line45 := late}
  if p.housingElection.chose &&
      (!p.stays.all Stay.supported || (p.stays.map Stay.days).sum > days ||
       p.housing.any (fun v => v.amount < v.lavishOrExtravagantPortion)) then
    throw "Reconcile the location, supported rates, days and eligible housing expenses."
  let r := form h
  if (r.currentDeducted > 0 || r.pastDeducted > 0) && (p.filingElection matches .unconfirmed) then
    throw "Supply the housing deduction statement required by §1.911-7(a)(3)."
  if r.housingExcluded > 0 && !(electionReady p.housingElection && canFile p.filingElection) then
    throw "Check the separate §911(a)(2) election and permission to reelect."
  if r.housingCost > income && 0 < h.employerProvided && h.employerProvided < income then
    throw "Reconcile employer and self-employment funding before carrying excess housing costs."
  let (earn,home) := expenseShares p income r
  if (p.expenses matches .soleServices ..) && h.employerProvided != 0 ||
      earn > r.earnedExcluded || home > r.housingExcluded then
    throw "Recompute Form 2555 line 44 by source of income, including any business loss."
  -- The statutory 2024 carry may fit even when the Part IX heading says
  -- to skip the 2025 form section. Present that amount separately.
  let claim49 := if r.housingCost > r.housingExcluded then r.pastDeducted else 0
  return ⟨days, !ordinary, income, r.housingCost, r.housingExcluded, r.earnedExcluded,
    late, earn, home, r.netExcluded - earn - home + late, r.currentDeducted, claim49,
    r.pastDeducted - claim49, r.nextYearOnly⟩

-- The AMT preferential amount cannot exceed the *unstacked* taxable
-- excess. Unoccupied brackets come from the modified regular worksheet.
def residualBands (total gain room0 room15 : Int) : Capital.Bands :=
  let taxed := max 0 (gain - max 0 room0)
  let high := max 0 (taxed - max 0 room15)
  ⟨total - gain, gain - taxed, taxed - high, high, 0⟩

theorem amt_bands (total gain room0 room15 : Int) (available : gain ≤ total) :
    Capital.allocate total gain gain room0 room15 = residualBands total gain room0 room15 := by
  simp only [Capital.allocate, residualBands, Capital.Bands.mk.injEq]
  omega

structure TaxInputs where
  filing : Filing
  taxable : Nat
  amti : Int
  dividends : Nat
  gain : Nat
  amtDividends : Nat
  amtGain : Nat

def TaxInputs.regular (t : TaxInputs) : Inputs := ⟨t.filing, t.taxable, t.dividends, t.gain, 0, 0⟩
def TaxInputs.alternative (t : TaxInputs) : Inputs := ⟨t.filing, 0, t.amtDividends, t.amtGain, 0, 0⟩

structure Tax where
  regular16 : Int
  tentative7BeforeCredit : Int
  deriving Repr, DecidableEq, ToJson

def stackedTaxes (t : TaxInputs) (amount : Nat) : Tax :=
  let excess := C.taxableExcessQ t.filing t.amti
  ⟨if t.taxable = 0 then 0 else Foreign.regular amount t.regular,
   if excess = 0 then 0 else Foreign.tentative amount excess t.regular t.alternative⟩

def taxInstructions (t : TaxInputs) (amount : Nat) : Tax :=
  let te := C.taxableExcessQ t.filing t.amti
  let line3 := afterExcess t.regular amount
  let ordinary : Int :=
    if t.taxable = 0 then 0 else if amount = 0 then Capital.regular t.regular else
      max 0 (Capital.regular line3 - C.line16Tax t.filing amount)
  let amt :=
    if te = 0 then 0 else if amount = 0 then roundDollar (Capital.tentativeQ te t.regular t.alternative) 1600 else
    let added := 16 * (amount : Int)
    let pref := min te (16 * ((t.amtGain : Int) + t.amtDividends))
    let zero := 16 * max 0 (C.maxZeroRate t.filing - TaxCode.Forms.ScheduleD.w14 line3)
    let to15 := 16 * (C.max15Rate t.filing - TaxCode.Forms.ScheduleD.w21 line3) - zero
    let b := residualBands (te + added) pref zero to15
    let ceiling := C.rate2628 t.filing b.ordinary + 15*b.fifteen + 20*b.twenty
    let line4 := min (C.rate2628 t.filing (te + added)) ceiling
    roundDollar (max 0 (line4 - C.rate2628 t.filing added)) 1600
  ⟨ordinary,amt⟩

open TaxCode.Forms.ScheduleD in
theorem tax_worksheets (t : TaxInputs) (amount : Nat) :
    stackedTaxes t amount = taxInstructions t amount := by
  by_cases zero : amount = 0
  · simp only [stackedTaxes, Foreign.regular, Foreign.tentative, taxInstructions, zero, ↓reduceIte]
  have reg := preferential_split t.regular amount zero
    (by simp [TaxInputs.regular]) (by simp [TaxInputs.regular]) (by simp [TaxInputs.regular])
  have sum : w10 t.alternative = (t.amtGain : Int) + t.amtDividends := by
    simp only [w10,w6,w2,w9,w7,TaxInputs.alternative]
    omega
  let te := C.taxableExcessQ t.filing t.amti
  have avail : min te (16 * ((t.amtGain : Int) + t.amtDividends)) ≤ te + 16 * (amount : Int) := by omega
  simp only [stackedTaxes, Foreign.regular, Foreign.tentative, taxInstructions, zero, ↓reduceIte, reg, sum]
  rw [amt_bands _ _ _ _ avail]
  rfl

inductive HousingPlan where
  | singleClaim
  | sharedJointly
  | apportioned
  | apart (taxHomesCommute homeToPartnersJob partnersHomeToJob : Bool)
  deriving Repr, ToJson, FromJson

structure Facts where
  filing : Filing
  first : Person
  -- A second Form 2555 is included on this return only when filing jointly.
  second : Option Person := none
  spouseClaimsHousingOnSeparateReturn : Bool := false
  housingPlan : HousingPlan := .singleClaim
  -- Other income and deductions have already been determined. The two
  -- Schedule 1 amounts and the student loan deduction are still to be taken.
  agiBefore911and221 : Int
  excluded931and933 : Nat := 0
  eligibleStudentInterest : Nat := 0
  belowAGIDeductions : Nat
  amtAdjustmentsToUnflooredTaxable : Int
  otherDisallowed2b : Nat := 0
  otherExclusionsDisallowedOnEarnings : Nat := 0
  dividends : Nat := 0
  gain : Nat := 0
  amtDividends : Nat := 0
  amtGain : Nat := 0
  deriving Repr, ToJson, FromJson

def bothMayClaim : HousingPlan → Bool
  | .apportioned => true
  | .apart a b c => !(a || b || c)
  | _ => false

def adverseSecondHome (p : Person) := p.housing.any (fun h => h.familyAbodeUnderAdverseConditions)

def consistent (x : Facts) (first second : Amount) :=
  let joint := x.filing == .mfj
  let both := first.line33 > 0 && (second.line33 > 0 || x.spouseClaimsHousingOnSeparateReturn)
  (!x.second.isSome || joint) && (!(x.housingPlan matches .sharedJointly) || joint) &&
  (!x.spouseClaimsHousingOnSeparateReturn || x.filing == .mfs || x.filing == .hoh) &&
  (!both || (bothMayClaim x.housingPlan && !adverseSecondHome x.first &&
    !x.second.any adverseSecondHome))

structure Projection where
  addBack2555 : Nat
  magi221 : Int
  deduction221 : Nat
  agi : Int
  schedule1AMagi : Int
  grossExclusionMagi : Int
  magi1411 : Int
  magi8960Lines42and44 : Int
  taxable : Nat
  amti : Int
  stack2c : Nat
  tax : Tax
  -- Sensitivity to reading (f) as limited to amounts excluded under (a).
  taxStackingExclusionsAlone : Tax
  deriving Repr, DecidableEq, ToJson

def projection (taxes : TaxInputs → Nat → Tax) (x : Facts) (a b : Amount) (extraCarry : Nat) : Projection :=
  let net := a.line45 + b.line45
  let add := net + a.line50 + b.line50 + extraCarry
  let basis221 := x.agiBefore911and221 + x.excluded931and933
  let student : Nat := match A.studentLoanPhase x.filing with
    | none => 0
    | some (lower,band) => (LoanRounding.amount x.eligibleStudentInterest lower band basis221).toNat
  let agi := x.agiBefore911and221 - (add : Int) - student
  let otherMagi := agi + x.excluded931and933
  let beforeFloor := agi - x.belowAGIDeductions
  let niitAdd := a.line42 + b.line42 + a.deferredWages + b.deferredWages -
    (a.earnings44 + b.earnings44 + x.otherExclusionsDisallowedOnEarnings)
  let stack := add - x.otherDisallowed2b
  let t : TaxInputs := ⟨x.filing, beforeFloor.toNat, beforeFloor + x.amtAdjustmentsToUnflooredTaxable,
    x.dividends, x.gain, x.amtDividends, x.amtGain⟩
  ⟨add, basis221, student, agi, otherMagi + add,
   otherMagi + (a.excludedGross + b.excludedGross), agi + niitAdd,
   agi + (a.line42 + b.line42 : Nat) - (a.earnings44 + b.earnings44 : Nat), t.taxable, t.amti, stack,
   taxes t stack, taxes t (net - x.otherDisallowed2b)⟩

theorem magi_on_same_return (x : Facts) (a b : Amount) (carry : Nat)
    (ha : a.excludedGross = a.line45 + a.earnings44 + a.housing44)
    (hb : b.excludedGross = b.line45 + b.earnings44 + b.housing44) :
    let p := projection stackedTaxes x a b carry
    p.magi221 = p.schedule1AMagi + p.deduction221 ∧
    p.grossExclusionMagi - p.schedule1AMagi =
      (a.earnings44 : Int) + a.housing44 + b.earnings44 + b.housing44 - a.line50 - b.line50 - carry := by
  simp only [projection, ha, hb]
  omega

theorem worksheet_to_schedule1A (x : Facts) (a b : Amount) (carry : Nat) :
    let p := projection stackedTaxes x a b carry
    let i : CheckFederalSenior.Income := ⟨100*p.agi,0,0,100*x.excluded931and933,0⟩
    CheckFederalSenior.scheduleMagi i (100*(a.line45+b.line45)) (100*(a.line50+b.line50+carry)) =
      100*p.schedule1AMagi := by
  simp only [CheckFederalSenior.scheduleMagi,CheckFederalSenior.agi,projection]
  omega

structure Bill where
  first : Amount
  second : Option Amount
  worksheet : Projection
  additionalCarryReading : Option Projection
  deriving Repr, DecidableEq, ToJson

def prepare (form : HomeCost → Return2555) (taxes : TaxInputs → Nat → Tax) (x : Facts) :
    Except String (Option Bill) := do
  let a ← person form x.first
  let spouse ← x.second.mapM (person form)
  let b := spouse.getD {}
  if !consistent x a b then
    throw "Recheck joint versus separate returns, double counting, commuting distance and the second household."
  if a.line27 + b.line27 + a.deferredWages + b.deferredWages == 0 then return none
  if x.otherExclusionsDisallowedOnEarnings > x.otherDisallowed2b then
    throw "Reconcile excluded items beyond line 44 with the total on the tax worksheet line 2b."
  let extra := a.additionalCarryUnder911c + b.additionalCarryUnder911c
  return some ⟨a, spouse, projection taxes x a b 0,
               if extra = 0 then none else some (projection taxes x a b extra)⟩

def unusual (b : Bill) := b.first.waiver || b.second.any (·.waiver) || b.additionalCarryReading.isSome

def run (x : Facts) : Outcome Bill :=
  match prepare International.lines2555 stackedTaxes x with
  | .error s => .needs s
  | .ok none => .outside
  | .ok (some b) => if unusual b then .special b else .ordinary b

def law (x : Facts) (y : Outcome Bill) : Prop :=
  match prepare instructions taxInstructions x with
  | .error reason => y = .needs reason
  | .ok none => y = .outside
  | .ok (some b) => (unusual b = false ∧ y = .ordinary b) ∨ (unusual b = true ∧ y = .special b)

theorem agrees (x : Facts) (y : Outcome Bill) : run x = y ↔ law x y := by
  have formEq := funext form_capacity
  have taxEq := funext (fun t => funext (tax_worksheets t))
  unfold law run
  rw [formEq, taxEq]
  cases prepare instructions taxInstructions x with
  | error e => exact eq_comm
  | ok t =>
    cases t with
    | none => exact eq_comm
    | some b => cases h : unusual b <;> simp [h, eq_comm]

def wages (pay : Nat) : Person :=
  { period := ordinaryPeriod 330
    payments := [{source := .employee, amount := pay}]
    housingElection := ⟨false,none,false⟩
    earnedElection := ⟨true,none,false⟩
    filingElection := .timely }

def employee : Facts :=
  let e := costAndPay 330
  { filing := .single
    first := {wages 205000 with housing := e.housing, housingElection := e.housingElection}
    agiBefore911and221 := 240000
    belowAGIDeductions := 15750
    amtAdjustmentsToUnflooredTaxable := 15750 }

def services : Facts :=
  { filing := .mfj
    first := { employee.first with
      payments := [{source := .selfService, amount := 150000}]
      expenses := .soleServices 50000 7065
      housing := [{kind := .rent, amount := 25800}] }
    agiBefore911and221 := 92065 + 150000 - 50000 - 7065
    eligibleStudentInterest := 2500
    belowAGIDeductions := 31500
    amtAdjustmentsToUnflooredTaxable := 31500 }

def residence := rule law run agrees services

def resolved (x : Facts) : Option Bill :=
  match run x with
  | .ordinary b | .special b => some b
  | _ => none

def laterCarry : Facts :=
  { employee with
    first := {wages 160000 with
      carryFrom2024 := 5000, housingElection := employee.first.housingElection,
      housing := [{kind := .rent,amount := 12000}]}
    agiBefore911and221 := 160000 }

def twoEarners : Facts :=
  { services with
    first := employee.first, second := some (wages 65000)
    agiBefore911and221 := 270000, eligibleStudentInterest := 0
    housingPlan := .sharedJointly }

def departure (day : Nat) : Facts :=
  { employee with
    first := {wages 40000 with period := departureMarch day}
    agiBefore911and221 := 40000 }

def delayed : Facts :=
  { employee with
    first := {wages 150000 with
      payments := [{source := .employee, amount := 150000},
        {source := .employee, amount := 8000, serviceYear := 2024}]
      previous := some ⟨366,121500⟩ }
    agiBefore911and221 := 158000 + 46000 }

def abroadHome (adverse : Bool) : Person :=
  {employee.first with
    housing := [{kind := .rent, amount := 21000},
      {kind := .rent, amount := 5000, closestAbode := false, familyAbodeUnderAdverseConditions := adverse}]}

def london (higher : Bool) : Person :=
  {employee.first with
    housing := [{kind := .rent, amount := 70000}]
    stays := [⟨365,⟨67000,18356⟩,if higher then some ⟨68600,18795⟩ else none⟩]}

set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 1000

theorem duration_and_departure :
    run {employee with first := {employee.first with period := ordinaryPeriod 329}} = .outside ∧
    run (departure 6) = .outside ∧
    (resolved (departure 7)).map (fun b => (b.first.waiver,b.first.days,b.first.line42)) =
      some (true,65,23151) := by decide +kernel

theorem separate_elections_and_late_filing :
    International.ready ⟨true,some 2019,false⟩ = true ∧
    International.ready ⟨true,some 2020,false⟩ = false ∧
    International.ready ⟨true,some 2020,true⟩ = true ∧
    canFile (.later true true false) = true ∧ canFile (.later true true true) = false ∧
    canFile (.later true false true) = true ∧ canFile (.later false false true) = false := by decide +kernel

def housingAmount (p : Person) := (person International.lines2555 p).toOption.map (·.line36)

theorem locality_and_adverse_placement :
    housingAmount (abroadHome false) = some 200 ∧ housingAmount (abroadHome true) = some 5200 ∧
    housingAmount (london false) = some 46200 ∧ housingAmount (london true) = some 47800 ∧
    housingAmount {london true with excludedGovernmentHousingAllowance := 3000} = some 44800 ∧
    International.normal29 276 = 29491 := by decide +kernel

theorem two_ceilings_one_home :
    (resolved twoEarners).map (fun b => (b.first.line42,b.second.map (·.line42),b.worksheet.addBack2555)) =
      some (130000,some 65000,213200) ∧
    bothMayClaim .sharedJointly = false ∧ bothMayClaim (.apart false false false) = true ∧
    bothMayClaim (.apart false true false) = false ∧
    (resolved {twoEarners with second := some employee.first}) = none := by decide +kernel

theorem salaried_full_year_california :
    (resolved employee).map (fun b => (b.first.line36,b.first.line42,b.worksheet.agi,b.worksheet.magi1411,
      b.worksheet.tax)) = some (18200,130000,91800,221800,⟨20408,962⟩) ∧
    (bothForeignWageTaxes (foreignWageElection true)).map (fun b =>
      (b.blockedFTC,b.tax.federalAGI,b.tax.californiaAGI,b.stackedRegular,b.tentativeBeforeCredit)) =
      some (37050,91800,240000,20408,962) := by constructor <;> decide +kernel

theorem earned_service_and_housing :
    (resolved services).map (fun b => (b.first.line43,b.first.earnings44,b.first.line45,b.first.line50)) =
      some (130000,49456,80544,5000) ∧
    (resolved services).map (fun b => (b.worksheet.magi221,b.worksheet.deduction221,b.worksheet.agi)) =
      some (185000,1250,98206) ∧
    (resolved services).map (fun b =>
      (b.worksheet.schedule1AMagi,b.worksheet.grossExclusionMagi,b.worksheet.magi1411)) =
      some (183750,228206,178750) ∧
    (resolved services).map (fun b =>
      (b.worksheet.tax.regular16,b.worksheet.taxStackingExclusionsAlone.regular16)) =
      some (13537,13037) := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem carry_without_current_deduction :
    min (28740 : Nat) 37950 - 20240 - (130000 - 126500) = 5000 ∧
    (resolved laterCarry).map (fun b =>
      (b.first.line49, b.first.additionalCarryUnder911c, b.worksheet.agi, b.worksheet.tax.regular16,
       b.additionalCarryReading.map (fun (w : Projection) => (w.agi,w.tax.regular16)))) =
      some (0,5000,30000,3420,some (25000,2220)) := by decide +kernel

theorem late_wages_use_prior_ceiling :
    (resolved delayed).map (fun b =>
      (b.first.line42, b.first.deferredWages, b.first.line45, b.worksheet.agi, b.worksheet.magi1411)) =
      some (130000,5000,135000,69000,204000) := by decide +kernel

def fullYearNIIT (f : Filing) (investmentCents : Nat) (adjustedDollars : Int) :=
  CheckFederalInvestment.assessment 12 (CheckFederalInvestment.threshold (.resident f))
    investmentCents (100*adjustedDollars)

theorem investment_with_delayed_wages :
    (resolved delayed).map (fun b =>
      let niit := fullYearNIIT .single 4600000
      let p := b.worksheet
      (p.magi8960Lines42and44,(niit p.magi1411).tax12000thsOfCent,
        (niit p.magi8960Lines42and44).tax12000thsOfCent)) = some (199000,152*1200000,0) := by decide +kernel

-- Notice 2026-25 §3 prints daily rates in their own column. These two
-- differ even from the annual rates divided by 365 and rounded to cents.
def atTwoHundredDays (old next : Rate) :=
  let divideYear := Markets.scaled next.annual 100 365
  let limit := fun rate => Stay.limit ⟨200,old,some rate⟩
  (limit next, limit {next with dailyCents := divideYear})

theorem published_daily_rates :
    atTwoHundredDays ⟨43700,11973⟩ ⟨46000,12306⟩ = (24612,25206) ∧
    atTwoHundredDays ⟨72100,19753⟩ ⟨82200,22466⟩ = (44932,45042) := by decide +kernel

def pendingStatement (days : Nat) : Facts :=
  let k := {ordinaryPeriod days with
    establishedResidentIncludingWholeTaxYear := true
    submittedForeignNonresidenceStatement := true}
  {employee with first := {employee.first with period := k, foreignNonresidentClaimPending := true}}

theorem alternate_tests_and_unknown_payment :
    run (pendingStatement 329) = .outside ∧
    (resolved (pendingStatement 330)).map (·.first.line42) = some 130000 ∧
    run {delayed with first := {delayed.first with previous := none}} =
      .needs "Supply the 2024 qualified days and exclusion already used." := by decide +kernel

def blocked (validLicense : Bool) : Person :=
  let period := {ordinaryPeriod 340 with
    blockedFullDays12 := 10
    prohibitedPeriodDays2025 := 10
    prohibitoryTravelRegulationsApply := true
    noTravelViolation := validLicense}
  {employee.first with
    period := period
    payments := [{source := .employee,amount := 10000,prohibitedPeriod := true},
                 {source := .employee,amount := 195000}],
    housing := [{kind := .rent,amount := 27000},
                {kind := .rent,amount := 3000,prohibitedPeriod := true}]}

theorem prohibited_days_pay_and_cost :
    (person International.lines2555 (blocked false)).toOption.map (fun a => (a.days,a.line27,a.line36)) =
      some (355,195000,6769) ∧
    (person International.lines2555 (blocked true)).toOption.map (fun a => (a.days,a.line27,a.line36)) =
      some (365,205000,9200) := by decide +kernel

theorem combine_before_rounding :
    let k := {ordinaryPeriod 330 with qualifyingPeriodDays2025IgnoringRestrictions := 220}
    let p := {employee.first with period := k, stays := [{days := 110}, {days := 110}]}
    (inputs p).approvedExpenseLimit29b = some 23507 ∧
    International.base32 220 = 12538 ∧
    (person International.lines2555 p).toOption.map (·.line36) = some 10969 := by
  decide +kernel

end TaxLaw.CheckForeignResidence
