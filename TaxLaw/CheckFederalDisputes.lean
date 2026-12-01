import TaxLaw.AmountsForPartYear
import TaxLaw.CheckFederalZonePenalty
import TaxLaw.InventorySaleAndRelatedRents

namespace TaxLaw.CheckFederalDisputes
open Lean StatutoryCheck

namespace Nonresident
open ExchangeGainLaw (Amount here both there)

inductive Expense where
  | ira | keoghSepOrSimple | selfEmployedInsurance
  | iraMilitary (activeDuty domiciledOutsideCA limitedByFederalAGI : Bool) (recomputedDollars : Nat)
  deriving Repr, ToJson, FromJson, DecidableEq

inductive Work where
  | selfEmployed401c1 | contractorReclassifiedByCA | other
  deriving Repr, ToJson, FromJson, DecidableEq

/-- One 540NR filer. SE income in columns D and E can differ from earned
    income from the specific business that established the health plan. -/
structure Claim where
  residentDays : Nat
  expense : Expense
  work : Work
  compensation : List Amount
  earnedFromPlanBusiness : List Amount
  selfEmploymentIncome : List Amount
  federalEarnedFromPlanBusiness : Int
  deductionColumnA : Nat
  deductionColumnD : Nat
  deriving Repr, ToJson, FromJson

def state (xs : List Amount) := (xs.map here).sum
def allSources (xs : List Amount) := (xs.map both).sum

theorem split_sources (xs : List Amount) :
    state xs = allSources xs - (xs.map there).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases h : i.residentWhenTaken <;>
      simp [state, allSources, here, both, there, h] at * <;> omega

/-- Income ceilings alone do not establish a deduction. The second ceiling
    retains §17203's federal base if §17307(b) does not reach §162(l). -/
structure HealthCeilings where
  if162l : Nat
  if17203BaseRetained : Nat
  deriving Repr, ToJson, DecidableEq

structure Statement where
  line : Nat
  californiaCompensation : Int
  californiaEarnedFromPlanBusiness : Int
  columnE : Nat
  disputedHealthCeilings : Option HealthCeilings
  considerItemizedMedicalExpenses : Bool
  deriving Repr, ToJson, DecidableEq

def reported (x : Claim) (amount : Nat) : Outcome Statement :=
  let earned := state x.earnedFromPlanBusiness
  let pay := state x.compensation
  match x.expense with
  | .ira | .iraMilitary .. => Outcome.ordinary (Statement.mk 20 pay earned amount none false)
  | .keoghSepOrSimple => .ordinary ⟨16,pay,earned,amount,none,false⟩
  | .selfEmployedInsurance =>
    if x.work = .contractorReclassifiedByCA then .special ⟨17,pay,earned,0,none,true⟩
    else .special ⟨17,pay,earned,amount,some ⟨earned.toNat,x.federalEarnedFromPlanBusiness.toNat⟩,false⟩

def portion (x : Claim) :=
  let numerator := state x.selfEmploymentIncome
  let total := allSources x.selfEmploymentIncome
  if x.deductionColumnA = 0 ∧ x.deductionColumnD = 0 then some 0
  else if 0 < total ∧ total < numerator then some x.deductionColumnD
  else Sourced.ratable x.deductionColumnA numerator total

def data (x : Claim) :=
  x.compensation ++ x.earnedFromPlanBusiness ++ x.selfEmploymentIncome

def residency : Outcome Statement := .needs "Reconcile the 2025 resident days and income periods."
def denominator : Outcome Statement := .needs "Resolve nonpositive annual self-employment income."

/-- Schedule CA (540NR), Section C, line 20. Exclude active-duty pay
    in recomputing the AGI limitation under §17140.5(d)(2). -/
def iraColumnC (x : Claim) : Option Nat :=
  match x.expense with
  | .ira => some 0
  | .iraMilitary active away limited recomputed =>
    some (if active && away && limited then recomputed - x.deductionColumnA else 0)
  | _ => none

def expectedIRA (x : Claim) : Option Nat :=
  match x.expense with
  | .ira => some x.deductionColumnA
  | .iraMilitary active away limited recomputed =>
    some (if limited ∧ away ∧ active then max x.deductionColumnA recomputed else x.deductionColumnA)
  | _ => none

theorem military_adjustment (x : Claim) :
    (iraColumnC x).map (x.deductionColumnA + ·) = expectedIRA x := by
  cases h : x.expense <;> simp [iraColumnC, expectedIRA, h]
  grind

def reconcileIRA : Outcome Statement :=
  .needs "Check military pay and the IRA amounts in columns A-D, including any separate election."

def compute (x : Claim) : Outcome Statement :=
  if x.residentDays > 365 || (x.residentDays == 0 && (data x).any Amount.residentWhenTaken) then residency
  else if x.residentDays == 365 then .outside
  else if let some adjustment := iraColumnC x then
    if x.deductionColumnA + adjustment != x.deductionColumnD then reconcileIRA
    else reported x (min x.deductionColumnD (state x.compensation).toNat)
  else if x.work == .selfEmployed401c1 then
    match portion x with
    | some n => reported x n
    | none => denominator
  else if x.work == .contractorReclassifiedByCA && x.expense == .selfEmployedInsurance then reported x 0
  else .outside

def selfEmployedLaw (x : Claim) (y : Outcome Statement) :=
  let e := state x.selfEmploymentIncome
  let d := allSources x.selfEmploymentIncome
  if x.deductionColumnA + x.deductionColumnD = 0 then y = reported x 0
  else if d ≤ 0 then y = denominator
  else if e > d then y = reported x x.deductionColumnD
  else y = reported x (min x.deductionColumnA (California.nearest (x.deductionColumnA * max e 0) d).toNat)

theorem portion_agrees (x : Claim) (y : Outcome Statement) :
    (match portion x with | some n => reported x n | none => denominator) = y ↔ selfEmployedLaw x y := by
  simp only [portion, Sourced.ratable, selfEmployedLaw]
  grind

def stateLaw (x : Claim) (y : Outcome Statement) :=
  if 365 < x.residentDays ∨ (x.residentDays = 0 ∧ (data x).any Amount.residentWhenTaken) then
    y = residency
  else if x.residentDays = 365 then y = .outside
  else if let some approved := expectedIRA x then
    if x.deductionColumnD = approved then
      y = reported x (min (allSources x.compensation - (x.compensation.map there).sum).toNat approved)
    else y = reconcileIRA
  else if x.work = .selfEmployed401c1 then selfEmployedLaw x y
  else if x.expense = .selfEmployedInsurance ∧ x.work = .contractorReclassifiedByCA then y = reported x 0
  else y = .outside

theorem state_agrees (x : Claim) (y : Outcome Statement) : compute x = y ↔ stateLaw x y := by
  have h := portion_agrees x y
  cases c : iraColumnC x <;>
    simp [compute, stateLaw, ← military_adjustment, c, ← split_sources, Nat.min_comm] <;> grind

def exampleClaim : Claim :=
  ⟨31,.selfEmployedInsurance,.selfEmployed401c1,
    [⟨true,200,300⟩,⟨false,3000,22000⟩],[⟨false,3000,7000⟩],[⟨false,3000,7000⟩],
    10000,4000,4000⟩

def sourceLimit := rule stateLaw compute state_agrees exampleClaim

def iraWages : Claim :=
  ⟨31,.ira,.other,[⟨true,500,0⟩,⟨false,0,22000⟩],[],[],0,2000,2000⟩

theorem ftb_columns :
    compute exampleClaim = .special ⟨17,3500,3000,1200,some ⟨3000,10000⟩,false⟩ ∧
    compute iraWages = .ordinary ⟨20,500,0,500,none,false⟩ ∧
    compute {exampleClaim with work := .contractorReclassifiedByCA, earnedFromPlanBusiness := []} =
      .special ⟨17,3500,0,0,none,true⟩ ∧
    compute {exampleClaim with residentDays := 365} = .outside := by decide +kernel

def militaryIRA : Claim :=
  ⟨0,.iraMilitary true true true 2000,.other,[⟨false,3000,0⟩],[],[],0,0,2000⟩

theorem military_pay :
    iraColumnC militaryIRA = some 2000 ∧
    compute militaryIRA = .ordinary ⟨20,3000,0,2000,none,false⟩ ∧
    compute {militaryIRA with compensation := [⟨false,500,0⟩]} = .ordinary ⟨20,500,0,500,none,false⟩ ∧
    compute {militaryIRA with expense := .ira} = reconcileIRA ∧
    compute {militaryIRA with expense := .iraMilitary true false true 2000} = reconcileIRA ∧
    compute {militaryIRA with deductionColumnD := 0} = reconcileIRA := by decide +kernel

def plan (hereAmount outsideAmount : Int) : Claim :=
  {exampleClaim with
    expense := .keoghSepOrSimple,
    selfEmploymentIncome := [⟨false,hereAmount,outsideAmount⟩], deductionColumnD := 3500}

theorem unequal_columns :
    portion (plan 10100 (-100)) = some 3500 ∧
    portion (plan 10000 0) = some 4000 ∧
    portion (plan (-1) 10001) = some 0 ∧
    compute (plan 0 0) = denominator := by decide +kernel

end Nonresident

namespace Redetermined
open CorporateEarningsLaw (RentAllocation redeterminedCharge assessedRents)

/-- One service at one property. Only include amounts of the kind
    described in §856(d)(7)(A). Use half cents for the aggregate of
    other services to preserve the §856(d)(7)(D) floors exactly. -/
structure Property where
  amountCents : Nat
  directTrustCostCents : Nat
  twiceOtherServiceAmountsCents : Nat
  annualPropertyAmountsCents : Nat
  deriving Repr, ToJson, FromJson

def small : Option Property → Bool
  | none => false
  | some p =>
    100 * (max (2*p.amountCents) (3*p.directTrustCostCents) + p.twiceOtherServiceAmountsCents) ≤
      2 * p.annualPropertyAmountsCents

/-- Facts for the third-party comparison pool, distinct from the REIT and
    its tenants. Each overlap is a single employer under §52(a) or (b). -/
structure SingleEmployer where
  withREIT : Bool
  withTRS : Bool
  withAnyTenant : Bool
  deriving Repr, ToJson, FromJson

structure Facts where
  rentDecrease482Cents : Nat
  significantSimilarServicesToOtherCustomers : Bool
  decreaseAtComparableChargesCents : Nat
  overlaps52 : Option SingleEmployer
  services856d7A : Option Property
  netLeasableSpace : Nat
  comparableNonrecipientSpace : Nat
  chargeSeparatelyStated : Bool
  trsGrossCents : Nat
  trsDirectCostCents : Nat
  rentTaxWaiverGranted : Bool
  decreaseInOtherDeductions482Cents : Nat
  interestDeductedCents : Nat
  commerciallyReasonableInterestCents : Nat
  netIncreaseForNontenantServices482Cents : Nat
  deriving Repr, ToJson, FromJson

def charge (x : Facts) (sheltered : Nat) : Nat :=
  let a : RentAllocation := {
    reduction := x.rentDecrease482Cents - sheltered
    within856TenantServiceThreshold := small x.services856d7A
    comparableRentsBP := if x.netLeasableSpace > 0 ∧ 4*x.comparableNonrecipientSpace ≥ x.netLeasableSpace
      then 2500 else 0
    separatelyStated := x.chargeSeparatelyStated
    serviceGross := x.trsGrossCents
    serviceDirectCost := x.trsDirectCostCents
    rentWaiver := x.rentTaxWaiverGranted
    decreasedDeductionsOtherThanRents := x.decreaseInOtherDeductions482Cents
    interestDeducted := x.interestDeductedCents
    commercialInterest := x.commerciallyReasonableInterestCents
    increasedNetNontenantServices := x.netIncreaseForNontenantServices482Cents }
  redeterminedCharge a

/-- These are tax amounts for the listed adjustments, in lieu of a §482
    allocation. A missing §52 record leaves both endpoints available. -/
structure Bill where
  noThirdPartyExceptionCents : Nat
  ifThirdPartyExceptionSustainedCents : Nat
  if856d9FAppliesCents : Option Nat
  deriving Repr, ToJson, DecidableEq

def reconcile : Outcome Bill := .needs "Reconcile the comparable portion or net leasable space."

def compute (x : Facts) : Outcome Bill :=
  let base := charge x 0
  let relieved := charge x (if x.significantSimilarServicesToOtherCustomers
    then x.decreaseAtComparableChargesCents else 0)
  let candidate := x.overlaps52.map fun g =>
    if g.withREIT || g.withTRS || g.withAnyTenant then base else relieved
  if x.decreaseAtComparableChargesCents > x.rentDecrease482Cents ||
      x.comparableNonrecipientSpace > x.netLeasableSpace then reconcile
  else if base == relieved then .ordinary ⟨base,base,some base⟩
  else .special ⟨base,relieved,candidate⟩

def belowOnePercent : Option Property → Prop
  | none => False
  | some p =>
    100*p.amountCents + 50*p.twiceOtherServiceAmountsCents ≤ p.annualPropertyAmountsCents ∧
    150*p.directTrustCostCents + 50*p.twiceOtherServiceAmountsCents ≤ p.annualPropertyAmountsCents

theorem small_iff (p : Option Property) : small p = true ↔ belowOnePercent p := by
  cases p <;> simp [small, belowOnePercent]
  omega

def protectedByOtherRule (x : Facts) :=
  x.rentTaxWaiverGranted ∨ belowOnePercent x.services856d7A ∨
    (x.chargeSeparatelyStated ∧ 0 < x.netLeasableSpace ∧
      25*x.netLeasableSpace ≤ 100*x.comparableNonrecipientSpace) ∨
    150*x.trsDirectCostCents ≤ 100*x.trsGrossCents

def independentAdjustments (x : Facts) :=
  x.decreaseInOtherDeductions482Cents + x.netIncreaseForNontenantServices482Cents +
    (x.interestDeductedCents - x.commerciallyReasonableInterestCents)

theorem charge_amount (x : Facts) (excluded : Nat) :
    (protectedByOtherRule x → charge x excluded = independentAdjustments x) ∧
    (¬protectedByOtherRule x →
      charge x excluded = independentAdjustments x + (x.rentDecrease482Cents - excluded)) := by
  simp [protectedByOtherRule, ← small_iff, charge, redeterminedCharge, assessedRents,
    independentAdjustments]
  grind

def billingLaw (x : Facts) (y : Outcome Bill) :=
  let other := independentAdjustments x
  let full := other + x.rentDecrease482Cents
  let reduced := full - x.decreaseAtComparableChargesCents
  let grouped := x.overlaps52.map fun g =>
    if ¬g.withAnyTenant ∧ ¬g.withTRS ∧ ¬g.withREIT then reduced else full
  if x.comparableNonrecipientSpace > x.netLeasableSpace ∨
    x.decreaseAtComparableChargesCents > x.rentDecrease482Cents then y = reconcile
  else (protectedByOtherRule x ∧ y = .ordinary ⟨other,other,some other⟩) ∨
    (¬protectedByOtherRule x ∧
      if x.significantSimilarServicesToOtherCustomers ∧ x.decreaseAtComparableChargesCents > 0
      then y = .special ⟨full,reduced,grouped⟩
      else y = .ordinary ⟨full,full,some full⟩)

theorem billing_agrees (x : Facts) (y : Outcome Bill) : compute x = y ↔ billingLaw x y := by
  have b := charge_amount x 0
  have r := charge_amount x x.decreaseAtComparableChargesCents
  by_cases p : protectedByOtherRule x
  · have bx := b.1 p
    have rx := r.1 p
    cases d : x.significantSimilarServicesToOtherCustomers <;> simp [compute, billingLaw, d, p, bx, rx] <;> grind
  · have bx := b.2 p
    have rx := r.2 p
    cases d : x.significantSimilarServicesToOtherCustomers <;> cases e : x.overlaps52 <;>
      simp [compute, billingLaw, d, e, p, bx, rx] <;> grind

def hotel : Facts :=
  ⟨80000,true,25000,some ⟨false,false,false⟩,none,100,24,true,125000,100000,false,5000,12000,10000,3000⟩

def serviceTax := rule billingLaw compute billing_agrees hotel

theorem partial_comparison :
    compute hotel = .special ⟨90000,65000,some 65000⟩ ∧
    compute {hotel with overlaps52 := some ⟨false,false,true⟩} = .special ⟨90000,65000,some 90000⟩ ∧
    compute {hotel with overlaps52 := none} = .special ⟨90000,65000,none⟩ ∧
    compute {hotel with significantSimilarServicesToOtherCustomers := false} =
      .ordinary ⟨90000,90000,some 90000⟩ := by decide +kernel

theorem independent_safe_harbors :
    compute {hotel with comparableNonrecipientSpace := 25} = .ordinary ⟨10000,10000,some 10000⟩ ∧
    charge {hotel with comparableNonrecipientSpace := 25, chargeSeparatelyStated := false} 0 = 90000 ∧
    charge {hotel with trsGrossCents := 149999} 0 = 90000 ∧
    charge {hotel with trsGrossCents := 150000} 0 = 10000 ∧
    small (some ⟨100,66,0,10000⟩) = true ∧
    small (some ⟨100,67,0,10000⟩) = false := by decide +kernel

end Redetermined

namespace Information
open California (Date)

inductive ReportMade where
  | plan6047d | ira408i | neither
  deriving Repr, ToJson, FromJson, DecidableEq

inductive Movement where
  | betweenQualifiedPlans | annuityExchange1035 | other
  deriving Repr, ToJson, FromJson, DecidableEq

inductive Period where
  | singleLife | jointWithDesignatedBeneficiary | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure Payments where
  fromOriginalCents : Nat
  fromSuccessorCents : Nat
  deriving Repr, ToJson, FromJson

/-- A series with a determinate annual payment. The annual amount is
    calculated for the original plan or contract as if unchanged. -/
structure Retirement where
  report : ReportMade
  payeeStatementFailure : Bool
  penaltyBeforeWaiversDollars : Nat
  distribution : Date
  transactionDate : Date
  transactionPrecedesDistributionIfSameDay : Bool
  movement : Movement
  lifeOrExpectancy : Period
  substantiallyEqualAtLeastAnnualAtTransfer : Bool
  requiredSeparationMissing72t3B : Bool
  annualDue2025Cents : Nat
  received2025 : Option Payments
  taxpayerCertifiedCombinedSeries : Bool
  reliedOnCertificateInReporting : Bool
  actualKnowledgeOfFailure : Bool
  reasonableCauseShown : Bool
  willfulNeglect : Bool
  deriving Repr, ToJson, FromJson

structure Assessment where
  sectionNumber : Nat
  ifLiteralCitationDollars : Nat
  if72q3BSubstitutedDollars : Nat
  deriving Repr, ToJson, DecidableEq

def provision (x : Retirement) := if x.payeeStatementFailure then 6722 else 6721
def same (x : Retirement) (n : Nat) : Outcome Assessment :=
  .ordinary ⟨provision x,n,n⟩
def annuity (x : Retirement) : Outcome Assessment :=
  .special ⟨provision x,x.penaltyBeforeWaiversDollars,0⟩

def dates : Outcome Assessment := .needs "Check the transaction and the 2025 distribution dates."
def certificate : Outcome Assessment := .needs
  "Establish continued aggregate payments or resolve the protection of reliance alone under section 6724(g)(2)-(4)."

def aggregate (x : Retirement) : Outcome Assessment :=
  match x.received2025 with
  | none => certificate
  | some p =>
    if x.annualDue2025Cents == 0 || p.fromOriginalCents + p.fromSuccessorCents != x.annualDue2025Cents then certificate
    else if x.movement == .annuityExchange1035 then annuity x
    else same x 0

def assess (x : Retirement) : Outcome Assessment :=
  let t := x.transactionDate
  let d := x.distribution
  let otherwise := same x x.penaltyBeforeWaiversDollars
  if !d.valid || d.year != 2025 then dates
  else if x.penaltyBeforeWaiversDollars == 0 || (x.reasonableCauseShown && !x.willfulNeglect) then same x 0
  else if x.report == .neither || x.movement == .other || x.lifeOrExpectancy == .other ||
      !x.substantiallyEqualAtLeastAnnualAtTransfer || !x.taxpayerCertifiedCombinedSeries ||
      !x.reliedOnCertificateInReporting || x.actualKnowledgeOfFailure ||
      (x.movement == .betweenQualifiedPlans && x.requiredSeparationMissing72t3B) then otherwise
  else if !t.valid then dates
  else if t.stamp ≤ 20231231 || d.stamp < t.stamp ||
      (d.stamp == t.stamp && !x.transactionPrecedesDistributionIfSameDay) then otherwise
  else aggregate x

def continued (x : Retirement) : Prop :=
  ∃ p, x.received2025 = some p ∧ 0 < x.annualDue2025Cents ∧
    p.fromSuccessorCents + p.fromOriginalCents = x.annualDue2025Cents

def combinedLaw (x : Retirement) (y : Outcome Assessment) : Prop :=
  (¬continued x ∧ y = certificate) ∨
  (continued x ∧ ((x.movement = .annuityExchange1035 ∧ y = annuity x) ∨
    (x.movement ≠ .annuityExchange1035 ∧ y = same x 0)))

theorem combined_agrees (x : Retirement) (y : Outcome Assessment) :
    aggregate x = y ↔ combinedLaw x y := by
  cases h : x.received2025 <;> simp [aggregate, combinedLaw, continued, h] <;> grind

def qualifyingReport (x : Retirement) : Prop :=
  x.report ≠ .neither ∧ x.taxpayerCertifiedCombinedSeries ∧ x.reliedOnCertificateInReporting ∧
    ¬x.actualKnowledgeOfFailure ∧ x.lifeOrExpectancy ≠ .other ∧ x.substantiallyEqualAtLeastAnnualAtTransfer ∧
    (x.movement = .annuityExchange1035 ∨
      (x.movement = .betweenQualifiedPlans ∧ ¬x.requiredSeparationMissing72t3B))
  deriving Decidable

def retirementLaw (x : Retirement) (y : Outcome Assessment) :=
  if ¬(x.distribution.valid ∧ x.distribution.year = 2025) then y = dates
  else if (¬x.willfulNeglect ∧ x.reasonableCauseShown) ∨ x.penaltyBeforeWaiversDollars = 0 then y = same x 0
  else if qualifyingReport x then
    if x.transactionDate.valid then
      if 20231231 < x.transactionDate.stamp ∧
          (x.transactionDate.stamp < x.distribution.stamp ∨
            (x.transactionDate.stamp = x.distribution.stamp ∧ x.transactionPrecedesDistributionIfSameDay))
      then combinedLaw x y else y = same x x.penaltyBeforeWaiversDollars
    else y = dates
  else y = same x x.penaltyBeforeWaiversDollars

theorem assess_agrees (x : Retirement) (y : Outcome Assessment) : assess x = y ↔ retirementLaw x y := by
  have h := combined_agrees x y
  cases m : x.movement <;> simp [assess, retirementLaw, qualifyingReport, m] <;> grind

/-- Keep the original §6724(a) JSON shape and the legacy decision procedure. -/
inductive Filing where
  | original (request : CheckFederalZonePenalty.Request)
  | retirement (facts : Retirement)
  deriving Repr

instance : ToJson Filing where
  toJson
    | .original x => toJson x
    | .retirement x => Json.mkObj [("retirement", toJson x)]

instance : FromJson Filing where
  fromJson? j := do
    match j.getObjVal? "retirement" with
    | .error _ => return .original (← fromJson? j)
    | .ok data =>
      if (j.getObjVal? "document").isOk then throw "Choose one filing."
      return .retirement (← fromJson? data)

inductive Answer where
  | original (result : Nat × Bool)
  | retirement (result : Assessment)
  deriving Repr, DecidableEq

instance : ToJson Answer where
  toJson
    | .original x => toJson x
    | .retirement x => toJson x

def present {A : Type} (f : A → Answer) : Outcome A → Outcome Answer
  | .outside => .outside
  | .needs why => .needs why
  | .ordinary a => .ordinary (f a)
  | .special a => .special (f a)

def run : Filing → Outcome Answer
  | .original x => present .original (CheckFederalZonePenalty.relief x)
  | .retirement x => present .retirement (assess x)

def law (x : Filing) (y : Outcome Answer) :=
  match x with
  | .original q => ∃ a, CheckFederalZonePenalty.waiveLaw q a ∧ y = present .original a
  | .retirement q => ∃ a, retirementLaw q a ∧ y = present .retirement a

theorem waiver_agrees (x : Filing) (y : Outcome Answer) : run x = y ↔ law x y := by
  cases x <;> simp [run, law, ← CheckFederalZonePenalty.waive_agrees, ← assess_agrees, eq_comm]

def waiver := rule law run waiver_agrees (.original CheckFederalZonePenalty.waiver.sample)

theorem original_json (x : CheckFederalZonePenalty.Request) :
    toJson (Filing.original x) = toJson x ∧
    toJson (run (.original x)) = toJson (CheckFederalZonePenalty.relief x) := by
  constructor
  · rfl
  · simp only [run]
    cases CheckFederalZonePenalty.relief x <;> rfl

def exchanged : Retirement :=
  ⟨.plan6047d,false,340,⟨2025,12,31⟩,⟨2024,1,1⟩,false,.annuityExchange1035,.singleLife,
    true,false,1200000,some ⟨400000,800000⟩,true,true,false,false,false⟩

def plan : Retirement := {exchanged with movement := .betweenQualifiedPlans, report := .ira408i}

theorem combined_payments :
    run (.retirement exchanged) = .special (.retirement ⟨6721,340,0⟩) ∧
    run (.retirement plan) = .ordinary (.retirement ⟨6721,0,0⟩) ∧
    assess {exchanged with payeeStatementFailure := true} = .special ⟨6722,340,0⟩ ∧
    assess {plan with received2025 := some ⟨400000,799999⟩} = certificate ∧
    assess {exchanged with received2025 := none, reasonableCauseShown := true} = same exchanged 0 ∧
    assess {exchanged with actualKnowledgeOfFailure := true} = same exchanged 340 := by decide +kernel

theorem only_after_movement :
    assess {plan with transactionDate := ⟨2023,12,31⟩} = same plan 340 ∧
    assess {plan with transactionDate := plan.distribution} = same plan 340 ∧
    assess {plan with transactionDate := plan.distribution, transactionPrecedesDistributionIfSameDay := true} =
      same plan 0 ∧
    assess {plan with reliedOnCertificateInReporting := false} = same plan 340 := by decide +kernel

end Information

end TaxLaw.CheckFederalDisputes
