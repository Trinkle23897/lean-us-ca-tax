import TaxLaw.SourceReading
import TaxLaw.Households

namespace TaxLaw.SALT
open SourceReading TaxCode.Individual

inductive Tax275 where
  | federalIncomeIncludingPayroll (allowable164f : Nat)
  | federalProfits | transferTaxes
  | foreignOrPossessionIncome (any901 : Bool)
  | realAllocatedToOther | chapter (number : String) | outsideList

/-- Amount denied *by §275*. Zero does not authorize a deduction. -/
def denied (n : Nat) : Tax275 → Nat
  | .federalIncomeIncludingPayroll a => n-a
  | .federalProfits | .transferTaxes | .realAllocatedToOther => n
  | .foreignOrPossessionIncome credit => if credit then n else 0
  | .chapter k => if ["37","41","42","43","44","45","46","50A","54"].contains k then n else 0
  | .outsideList => 0

def disallow : Article "US:275" :=
  ⟨direct (fun _ : Nat × Tax275 => true) (fun x => denied x.1 x.2)⟩

theorem no_double_foreign (n : Nat) : denied n (.foreignOrPossessionIncome true) = n := rfl

inductive Authority where
  | statePossessionSubdivisionDC | qualifiedTribe7871 | foreign | other
  deriving DecidableEq

inductive PaymentKind where
  | real | annualAdValoremPersonal | income | warExcess | other

inductive Destination where
  | neither | current | subjectTo164Limit | propertyCost | reduceAmountRealized
  deriving DecidableEq

-- For a paid or accrued levy, with no §275 bar. §164(a)'s last
-- sentence concerns taxes OTHER than the listed taxes. Personal
-- general sales tax election handled separately under (b)(5).
def classify (place : Authority) (kind : PaymentKind) (individual businessOr212
    incomeReplacedBySales : Bool) (acquiredOrDisposed : Option Bool) : Destination :=
  if place == .other then .neither else
  let foreign := place == .foreign
  let other := match acquiredOrDisposed with
    | some true => Destination.propertyCost
    | some false => .reduceAmountRealized
    | none => if businessOr212 then .current else .neither
  match kind with
  | .real => if !individual || businessOr212 then .current
             else if foreign then .neither else .subjectTo164Limit
  | .annualAdValoremPersonal => if foreign then other else
             if !individual || businessOr212 then .current else .subjectTo164Limit
  | .income => if foreign then .current else if incomeReplacedBySales then .neither
             else if individual then .subjectTo164Limit else .current
  | .warExcess => if foreign || !individual then .current else .subjectTo164Limit
  | .other => other

theorem foreign_business (buy : Option Bool) :
    classify .foreign .real true true false buy = .current ∧
    classify .foreign .real true false false buy = .neither := ⟨rfl,rfl⟩

def allowedOnBenefit (n maintenanceInterest : Nat) (valueIncrease : Bool) :=
  if valueIncrease then min n maintenanceInterest else n

theorem assessment_exception (n allowable : Nat) :
    allowedOnBenefit n allowable true ≤ n ∧ allowedOnBenefit n 0 true = 0 := by
  simp [allowedOnBenefit]; omega

-- Where local law makes neither party liable the lien-date holder
-- is regarded as liable. For the accrual exception only the otherwise
-- unclaimable portion is accelerated.
def deemedAccrual (a : Nat) (accrual election461c : Bool) (noneOtherYear : Nat) :=
  if accrual && !election461c then min a noneOtherYear else 0

inductive Issue where
  | levy (amount denied275 maintenanceInterest : Nat) (increasesValue : Bool)
      (authority : Authority) (kind : PaymentKind) (individual businessOr212 salesElection : Bool)
      (acquiredOrDisposed : Option Bool)
  | cashResident (books : Ledger) (filing : Filing) (agi excluded911931933 : Int)
  | dayAllocation (t : Transfer) (cash election461c : Bool) (otherwiseNeverAccrued : Nat)
  | paidForInterestAsShareholder (permittedTax : Nat) (reimbursed : Bool)
  | distribution (tax2601OrFormerState2604AttributableToIncludedTransfer : Nat)
      (section666applies paidByExtendedDeadline : Bool)
  | selfEmployment (tax1401 additional1401b2 : Nat)

inductive Consequence where
  | amount (destination : Destination) (amount : Nat)
  | itemized (amount : Nat)
  | transfer (denominator seller buyer : Nat) (cashDay : Option Date) (deemedAccrued : Nat)
  | allocate (company shareholder : Nat)
  | gst (amount : Nat) (deemedYearEnd : Bool)
  | businessNotEmployment (numeratorForHalfDollars : Nat)

def federal : Issue → Consequence
  | .levy n bar m b p k i a s d =>
    let dst := classify p k i a s d
    .amount dst (if dst == .neither then 0 else allowedOnBenefit (n-bar) m b)
  | .cashResident li f a ex => .itemized (min (split li).federalBeforeCap (B.saltCap f (a+ex)).toNat)
  | .dayAllocation t cash e u => .transfer (days t) (sellerPart t) (buyerPart t)
       (if cash then imputedPayment t else none) (deemedAccrual (prorated t) (!cash) e u)
  | .paidForInterestAsShareholder n paid => if paid then .allocate 0 n else .allocate n 0
  | .distribution n bar timely => if bar then .gst 0 false else .gst n timely
  | .selfEmployment n add => .businessNotEmployment (n-add)

def taxesPaid : Article "US:164" := ⟨direct (fun _ => true) federal⟩

inductive StateIssue where
  | floorBefore17077 (books : Ledger)
  | stateLocalForeignIncomeWarProfits | salesElection | federal164b6
  | entity (chapter10_5To10_7OrPart11 : Bool)

inductive StateDisposition where | property (eligible : Nat) | barred | disapplied | refer
  deriving DecidableEq

def state : StateIssue → StateDisposition
  | .floorBefore17077 li => .property (split li).stateBeforeLimit
  | .stateLocalForeignIncomeWarProfits | .salesElection => .barred
  | .federal164b6 => .disapplied
  | .entity barred => if barred then .barred else .refer

def adjustments : Article "CA:17220" := ⟨direct (fun _ => true) state⟩

theorem federal_schedule (p : Personal.Prepared) (x : Personal.Input) (li : Ledger)
    (h : p.h.stateLocalTaxes = (split li).federalBeforeCap) :
    federal (.cashResident li p.h.filing (Personal.federal x p true).line.agi p.events.excludedWages) =
    .itemized (Personal.federal x p true).audit.line2a.toNat := by
  have hx : (withScheduleCQbi p.h).stateLocalTaxes = p.h.stateLocalTaxes ∧
      (withScheduleCQbi p.h).filing = p.h.filing := by
    unfold withScheduleCQbi; split <;> simp
  let m := (Personal.agiSteps x (withScheduleCQbi p.h)).agi
  change Consequence.itemized (min _ (B.saltCap _ (m - _ + _)).toNat) =
    .itemized (B.saltDeduction (withScheduleCQbi p.h) m).toNat
  simp only [B.saltDeduction,hx.1,hx.2,h,Int.sub_add_cancel]
  congr 1
  omega

structure Benefit where
  amount : Nat
  actualReductionPortion : Nat
  separateUnexpiredCarryPortion : Nat

def benefited (x : Benefit) := min x.amount (x.actualReductionPortion+x.separateUnexpiredCarryPortion)

inductive CreditAdjustment where
  | credit46 | foreign | other (downwardOrSimilar : Bool) (priorAllowable : Benefit)

def increase : CreditAdjustment → Nat
  | .other true b => benefited b
  | _ => 0

inductive RecoveredItem where
  | deduction (x : Benefit)
  | adjustment (x : CreditAdjustment)
  | retained (excludedUnderOrdinary : Nat) (deductibleOnlyFor531or541 : Benefit)

inductive Treatment where | excluded (amount : Nat) | increaseTax (amount : Nat)
  deriving DecidableEq

def consequences : RecoveredItem → Treatment
  | .deduction x => .excluded (x.amount-benefited x)
  | .adjustment x => .increaseTax (increase x)
  | .retained n x => .excluded (n+(x.amount-benefited x))

def recovery : Article "US:111" := ⟨direct (fun _ => true) consequences⟩

def stateCredits : Article "CA:17142" := ⟨direct (fun _ => true) increase⟩

def smogInterest : Article "CA:17139.5" := ⟨direct (fun x : Bool × Nat => !x.1) (·.2)⟩

theorem exclude_recovery (x : Benefit) :
    Rules.Clauses (x.amount > 0) (x.actualReductionPortion+x.separateUnexpiredCarryPortion = 0)
      (.excluded 0) (.excluded (x.amount-benefited x)) (.excluded x.amount)
      (consequences (.deduction x)) := by
  simp [Rules.Clauses,consequences,benefited]; omega

theorem live_credit (n : Nat) :
    increase (.other true ⟨n,0,n⟩) = n ∧ increase .foreign = 0 ∧ increase .credit46 = 0 := by
  simp [increase,benefited]

theorem state_removes (h : Household) (a : California.Adjustments) (agi ss : Int) (n : Nat) :
    California.stateAGI h {a with otherSubtractions := a.otherSubtractions + n} (agi+n) ss =
    California.stateAGI h a agi ss := by
  unfold California.stateAGI; dsimp; omega

theorem fourth_payment (d : Payments.Deposits) (p q : SALT.Deposit)
    (a : 20250915 < p.on.stamp ∧ p.on.stamp ≤ 20251231) (b : p.on.year = 2025)
    (c : 20260101 ≤ q.on.stamp ∧ q.on.stamp ≤ 20260115) (f : q.on.year = 2026)
    (h : p.amount = q.amount) :
    Payments.dated d p = Payments.dated d q ∧ paid2025 [p] = paid2025 [q] + p.amount := by
  constructor
  · unfold Payments.dated
    grind
  · simp [paid2025,b,f]

-- $3,000 fourth installment before vs after year end. Both timely.
-- The supplementary comparisons change election, refund history,
-- foreign real property, and the share assigned to a home buyer.
def sample (i : Nat) : Return :=
  let due := if i == 1 then California.Date.mk 2026 1 2 else California.Date.mk 2025 12 31
  let earlier := Itemized2024.mk .single 0 false 8000 (if i == 4 then 3400 else 4200)
    500 22000 70000 true
  let refund := Refund.mk 2000 (some ⟨⟨2025,4,15⟩,500⟩) (.income earlier)
  let election := if i == 2 then Election.receipts [⟨.vehicle,true,true,9000,7600,true⟩] else .income
  let transfer := Transfer.mk ⟨2025,1,1⟩ ⟨2025,12,31⟩ ⟨2025,7,1⟩ 3650 false true none
  let li := Ledger.mk true 2000 [⟨due,3000⟩] 0 0
    (if i == 3 || i == 4 then some refund else none) election
    15000 0 (if i == 6 then some transfer else none) (if i == 5 then 5000 else 0)
  let blank := Payments.Deposits.mk none 0 ⟨0,0,0,0⟩ 0
  {income := {Cases.baseline with localTaxes? := some li},
    payments := some ⟨{blank with withheld := 12000}, blank, 0⟩}

end TaxLaw.SALT
