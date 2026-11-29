import TaxLaw.CorporateUS

namespace TaxLaw.Corp
open Lean California.Enterprise
/-! Ordinary C corporations. California income, adjustments and credits
    refer to the entity, not an owner. No unitary or combined CA report.
    §59(k) and §59A inputs still use their own required federal groups. -/

structure Activities where
  incorporatedHere : Bool
  qualifiedHere : Bool
  commerciallyDomiciledHere : Bool
  activeForProfit : Bool
  sales : Factor
  property : Factor
  payroll : Factor
  firstTaxableYearAfterSOS : Bool
  reorganizedSolelyToAvoid : Bool
  daysInYear : Nat
  noBusinessDuringShortYear : Bool
  deriving ToJson, FromJson, Repr

theorem sufficient_factor (a : Factor) (cut : Nat) :
    a.exceeds cut = true ↔ min cut (a.total/4) < a.here := by
  simp only [Factor.exceeds, decide_eq_true_eq]; omega

def nexus (a : Activities) :=
  doingBusiness a.activeForProfit (a.incorporatedHere || a.commerciallyDomiciledHere)
    a.sales a.property a.payroll

def firstYear (a : Activities) :=
  (a.incorporatedHere || a.qualifiedHere) && a.firstTaxableYearAfterSOS && !a.reorganizedSolelyToAvoid

def shortYear (a : Activities) := a.daysInYear ≤ 15 && a.noBusinessDuringShortYear

def status (a : Activities) (doing : Bool) : Minimum :=
  if shortYear a then .exempt
  else if !(doing || a.incorporatedHere || a.qualifiedHere) then .incomeOnly
  else if firstYear a then .eligibleFirstYear else .franchise

theorem registration_floor (a : Activities) (d : Bool) (q : a.qualifiedHere = true)
    (y : firstYear a = false) (s : shortYear a = false) :
    minimum (status a d) = 800 := by simp [minimum, status, s, q, y]

theorem first_year_antiavoidance (a : Activities) (h : a.reorganizedSolelyToAvoid = true) :
    firstYear a = false := by simp [firstYear, h]

theorem short_year_exception (a : Activities) (d : Bool)
    (h : a.noBusinessDuringShortYear = true) (n : a.daysInYear ≤ 15) :
    minimum (status a d) = 0 := by simp [status, shortYear, h, n, minimum]

/-- 15 USC §381(a)(1), (b). Facts for the entire year in interstate
    commerce, including digital activity. No combined reporting. -/
structure Solicitation where
  interstateTangibleOnly : Bool
  onlySolicits : Bool
  ordersApprovedOutside : Bool
  goodsShippedFromOutside : Bool
  deriving Repr, ToJson, FromJson

def protectedSale (incorporatedHere : Bool) (s : Solicitation) : Bool :=
  !incorporatedHere && s.interstateTangibleOnly && s.onlySolicits &&
  s.ordersApprovedOutside && s.goodsShippedFromOutside

theorem protection_iff (incorporated : Bool) (s : Solicitation) :
    protectedSale incorporated s = true ↔ incorporated = false ∧ s.interstateTangibleOnly = true ∧
    s.onlySolicits = true ∧ s.ordersApprovedOutside = true ∧ s.goodsShippedFromOutside = true := by
  simp [protectedSale, and_assoc]

inductive Apportion where
  | allHere | singleSales | allElsewhere
  deriving Repr, ToJson, FromJson
inductive StateDeduction where
  /-- Discrete amount allowable this year after timing and payment analysis. -/
  | paidOrAccrued (allowable : Nat)
  /-- Only where payment or permitted accrual supports exactly this amount. -/
  | currentLiabilityDeductible
  deriving Repr, ToJson, FromJson

def deduct (d : StateDeduction) (calculated : Int) : Nat :=
  match d with
  | .paidOrAccrued n => n
  | .currentLiabilityDeductible => calculated.toNat

structure State where
  activities : Activities
  apportionment : Apportion
  solicitation : Option Solicitation := none
  bankOrFinancial : Bool := false
  ordinaryNOL : Nat := 0
  eligibleDisaster : Nat := 0
  amtAdjustmentAfterSourcing : Int := 0
  aceDifferenceAfterSourcing : Int := 0
  priorACEIncrease : Nat := 0
  eligibleAMTNOL : Nat := 0
  eligibleAMTDisaster : Nat := 0
  businessAboveTMT : Nat := 0
  businessBelowTMT : Nat := 0
  priorMinimumCredit : Nat := 0
  lowIncomeHousingCredit : Nat := 0
  unusedSpecialCreditAgainstAMT : Nat := 0
  deriving ToJson, FromJson, Repr

structure Corporation2025 where
  /-- The one common starting amount is BEFORE deducting state income taxes. -/
  operatingProfit : Int
  federalAdjustment : Int
  stateAdjustmentBeforeSourcing : Int
  nonbusinessHere : Int
  nonbusinessElsewhere : Int
  stateDeduction : StateDeduction
  us : Federal
  state : State
  deriving Repr, ToJson, FromJson

/-- Calendar-year extension for ordinary NOLs denied under §24416.24(b). -/
def extensionYears (vintage : Nat) (actuallyDenied : Bool) :=
  if !actuallyDenied then 0 else
  if vintage < 2024 then 3 else if vintage = 2024 then 2 else if vintage = 2025 then 1 else 0

theorem california_suspension (income : Int) (ordinary : Nat) :
    (income ≥ 1000000 → allowedNOL income ordinary = 0) ∧
    (income < 1000000 → allowedNOL income ordinary = ordinary) := by
  unfold allowedNOL; split <;> omega

def parameters (c : State) (classification : Minimum) (profit : Int) : Corporation :=
  let before := profit + c.amtAdjustmentAfterSourcing
  { financial := c.bankOrFinancial, status := classification,
    incomeBeforeNOL := profit, suspensionIncome := profit, eligibleNOL := c.ordinaryNOL,
    eligibleDisaster := c.eligibleDisaster,
    scheduleP := ⟨before, before+c.aceDifferenceAfterSourcing, c.priorACEIncrease,
                   c.eligibleAMTDisaster, c.eligibleAMTNOL⟩,
    priorAMT := c.priorMinimumCredit, businessAboveTMT := c.businessAboveTMT,
    businessBelowTMT := c.businessBelowTMT, uncappedBelowTMT := c.lowIncomeHousingCredit,
    eligibleAMTCredit := c.unusedSpecialCreditAgainstAMT }

def assessed (p : Corporation) (protectedTrade : Bool) : CorporateLine :=
  if protectedTrade || p.status == .exempt then
    let m := minimum p.status
    ⟨0, m, m, 0, 0, 0, 0, m⟩
  else corporate p

theorem protected_floor (c : Corporation) :
    (assessed c true).tax = minimum c.status ∧ (assessed c true).taxable = 0 := by
  simp [assessed]

theorem disaster_survives (c : Corporation) (high : c.suspensionIncome ≥ 1000000) :
    (corporate c).taxable = max 0 (c.incomeBeforeNOL - c.eligibleDisaster) := by
  simp [corporate, allowedNOL, California.pos, Int.not_lt.mpr high]

structure Both where
  doingBusiness : Bool
  classification : Minimum
  protectedTrade : Bool
  caBeforeLoss : Int
  caNOLSuspended : Bool
  caTaxDeductibleFederally : Nat
  federal : FederalTax
  california : CorporateLine
  netTax : Int
  deriving Repr, ToJson

def combine (x : Corporation2025) (here : Int) (does : Bool) : Both :=
  let c := x.state
  let a := c.activities
  let st := status a does
  let protectedTrade := c.solicitation.any (protectedSale a.incorporatedHere)
  let profit := here + x.nonbusinessHere
  let ca := assessed (parameters c st profit) protectedTrade
  let paid := deduct x.stateDeduction ca.tax
  let base := x.operatingProfit + x.federalAdjustment + x.nonbusinessHere + x.nonbusinessElsewhere
  let us := federal (base - paid) x.us
  ⟨does, st, protectedTrade, profit, !protectedTrade && profit ≥ 1000000, paid, us, ca, ca.tax + us.netTax⟩

theorem no_deduction_loop (x : Corporation2025) (here : Int) (does : Bool) (d : StateDeduction) :
    (combine {x with stateDeduction := d} here does).california = (combine x here does).california := by rfl

theorem paid_once (x : Corporation2025) (here : Int) (does : Bool) :
    let l := combine x here does
    l.federal.beforeLoss + l.caTaxDeductibleFederally =
      x.operatingProfit + x.federalAdjustment + x.nonbusinessHere + x.nonbusinessElsewhere := by
  simp only [combine, federal]; omega

theorem sum (x : Corporation2025) (here : Int) (does : Bool) :
    let t := combine x here does
    t.netTax = t.california.tax + t.federal.netTax := by rfl

def calculate (x : Corporation2025) : Except String Both := do
  validate x.us
  let c := x.state
  let a := c.activities
  let some d := nexus a | throw "In-state factor exceeds total"
  if a.daysInYear = 0 || a.daysInYear > 365 ||
      (a.noBusinessDuringShortYear && (a.activeForProfit || a.sales.here > 0 || a.payroll.here > 0)) then
    throw "Review California short-period or business facts"
  let worldwide := x.operatingProfit + x.stateAdjustmentBeforeSourcing
  let here ← match c.apportionment with
    | .allHere => pure worldwide
    | .allElsewhere => pure 0
    | .singleSales =>
      if c.bankOrFinancial then throw "Special industry apportionment must be resolved"
      else match singleSales worldwide a.sales with
        | none => throw "Review Schedule R sales factor"
        | some amt => pure amt
  if shortYear a && (here != 0 || x.nonbusinessHere != 0 || c.amtAdjustmentAfterSourcing != 0) then
    throw "Review income-only liability in short year"
  if c.solicitation.isSome && x.nonbusinessHere != 0 then
    throw "Solicitation protection and separately allocated income require review"
  if c.bankOrFinancial && !d then throw "Review bank nexus and substitute tax"
  if c.solicitation.isSome && !(c.solicitation.any (protectedSale a.incorporatedHere)) then
    throw "Solicitation facts do not establish PL 86-272 protection"
  let out := combine x here d
  if x.us.regularFTC > out.federal.regular then throw "Regular foreign credit exceeds regular tax"
  return out
end TaxLaw.Corp
