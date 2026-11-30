import TaxLaw.RegionalRefundOffsets
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

structure PreparingCollection where
  agency : AllocatingAgency
  ordinance7202_6 : Bool
  ordinanceDeclaredInvalid : Bool
  collectedCents : Nat
  priorPaidCents : Nat
  incurredAndBilledDirectCents : Nat
  incurredAndBilledIndirectCents : Nat
  disputed : Bool
  financeDirectorMonthlyRulingCents : Option Nat
  deriving Repr, ToJson, FromJson
def agencyPrepCap (district : Bool) := if district then 17500000 else 57000000
def allowedLocalPrep (x : PreparingCollection) (district : Bool) : Option Nat :=
  let billed := x.incurredAndBilledDirectCents + x.incurredAndBilledIndirectCents
  let monthly := if x.disputed then x.financeDirectorMonthlyRulingCents else some billed
  monthly.map fun amount => min amount (agencyPrepCap district - x.priorPaidCents)
theorem total_preparation_limit (x : PreparingCollection) (district : Bool)
    (n : Nat) (p : x.priorPaidCents ≤ agencyPrepCap district)
    (h : allowedLocalPrep x district = some n) :
    x.priorPaidCents + n ≤ agencyPrepCap district := by
  unfold allowedLocalPrep at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨a,_,ha⟩ := h
  omega
def preparationRows (key : String) (x : PreparingCollection) : Plan RegionalEffect :=
  let district := key == "7272"
  let body := if district then x.agency == .district
    else x.agency == .redevelopment && x.ordinance7202_6
  let bill := allowedLocalPrep x district
  let invalid := body && !district && x.ordinanceDeclaredInvalid
  ⟨key,[[clause body False (.instruction "Pay incurred and billed monthly costs, including necessary procedures, programming, regulations, forms, instructions and Government Code §11256 direct and indirect costs."),
    clause (body && bill.isSome) False (.cents (bill.getD 0)),
    clause (body && x.disputed) False (.instruction "Director of Finance finally resolves disputed charges."),
    clause invalid False (.instruction "Distribute collected revenues to the city where the agency operates. The Board need not refund them."),
    clause invalid False (.cents x.collectedCents)]]⟩
def localPrepExample (district : Bool) : PreparingCollection :=
  ⟨if district then .district else .redevelopment,!district,!district,2000000,
    agencyPrepCap district-18000,24000,9000,false,none⟩

structure TaxRevenueWeight where
  totalCents : Nat
  sections6051_7And6201_7Cents : Nat
  ratePPM : Nat
  deriving Repr, ToJson, FromJson
def reducedRevenueYear (year : Nat) := year ≥ 2008 && year ≤ 2014
def equalizedRevenue (year : Nat) (r : TaxRevenueWeight) : Rat :=
  let removed := if reducedRevenueYear year then r.sections6051_7And6201_7Cents else 0
  ((r.totalCents-removed : Nat) : Rat) / r.ratePPM
structure CommissionBudget where
  firstFiscalYear : Nat
  agency : AllocatingAgency
  boardAndFinanceConcur : Bool
  -- Approved Alternative 4C charge. For §7273 this is the full
  -- district pool; for §7204.3 it is the individual local charge.
  costBudget4CCents : Nat
  budgetActOn : Date
  revisedCostCents : Option Nat
  revisionSignificant : Bool
  revisionBudgetControlsMet : Bool
  financeNotifiesChairOn : Option Date
  adjustmentEffective : Date
  attributedActualTwoPriorCents : Nat
  attributedRecoveredTwoPriorCents : Nat
  local4CRemoved6051_7And6201_7 : Bool
  districtOperativeDuringYear : Bool
  -- Split intervals with different rates. For a new district, use
  -- its estimated revenue and actual number of quarterly allocations.
  focalRevenues : List TaxRevenueWeight
  otherRevenues : List TaxRevenueWeight
  allocationQuarters : Nat
  deriving Repr, ToJson, FromJson
def revisionAllowed (x : CommissionBudget) :=
  let d := x.adjustmentEffective
  x.revisedCostCents.isSome && x.revisionSignificant && x.revisionBudgetControlsMet &&
    d.valid && civilDay ⟨x.firstFiscalYear,7,1⟩ ≤ civilDay d &&
    civilDay d < civilDay ⟨x.firstFiscalYear+1,7,1⟩ &&
    x.financeNotifiesChairOn.any (fun n => n.valid && civilDay n + 30 ≤ civilDay d)
def revised4CCosts (x : CommissionBudget) :=
  if revisionAllowed x then x.revisedCostCents.getD x.costBudget4CCents else x.costBudget4CCents
def twoYearChargeCorrection (x : CommissionBudget) :=
  (x.attributedActualTwoPriorCents : Int) - x.attributedRecoveredTwoPriorCents
def localRevenueShare (x : CommissionBudget) : Option Rat :=
  let all := x.focalRevenues ++ x.otherRevenues
  let weight := equalizedRevenue x.firstFiscalYear
  let total := (all.map weight).sum
  if all.any (fun r => r.ratePPM == 0 || r.sections6051_7And6201_7Cents > r.totalCents)
       || total ≤ 0 then none
  else some ((x.focalRevenues.map weight).sum / total)
def costAgency (x : CommissionBudget) (district : Bool) :=
  if district then x.agency == .district else burnsAgency x.agency
def assessmentCost (x : CommissionBudget) (district : Bool) : Option Rat := do
  guard (costAgency x district && x.firstFiscalYear ≥ 2006 && x.boardAndFinanceConcur)
  guard (district || !reducedRevenueYear x.firstFiscalYear || x.local4CRemoved6051_7And6201_7)
  let share ← if district then localRevenueShare x else some 1
  return (revised4CCosts x : Rat) * share + (twoYearChargeCorrection x : Rat)
def allocationCountOK (district : Bool) (q : CommissionBudget) :=
  q.allocationQuarters == 4 || (district && q.districtOperativeDuringYear &&
    q.allocationQuarters ≥ 1 && q.allocationQuarters ≤ 4)
def serviceCostRows (key : String) (district : Bool) (x : CommissionBudget) : Plan RegionalEffect :=
  let applies := costAgency x district && x.firstFiscalYear ≥ 2006
  let amount := assessmentCost x district
  let approved := amount.isSome
  let first := [clause approved False (regionalMoney (amount.getD 0)),
    clause (applies && !approved) False
      (.review "Confirm concurrence of Finance, approved Alternative 4C costs and eligible weighted revenues.")]
  let method := regionalRow applies (if district then
    "Charge administrative services in addition to preparation, using Alternative 4C and rate-equalized revenue shares."
    else "Apply Alternative 4C of the November 2004 Board report.")
  let revision := [clause (approved && x.revisedCostCents.isSome) (¬revisionAllowed x)
      (RegionalEffect.instruction "Apply the approved significant current-year revision subject to budget controls and 30-day notice to the joint committee chair."),
    clause (approved && revisionAllowed x) False
      (RegionalEffect.cents ((revised4CCosts x : Int)-x.costBudget4CCents))]
  let correct := [clause approved False (RegionalEffect.cents (twoYearChargeCorrection x))]
  let quarterly := [clause (approved && allocationCountOK district x) False
      (regionalMoney ((amount.getD 0) / x.allocationQuarters)),
    clause (approved && !allocationCountOK district x) False
      (.review "Establish the number of quarterly allocations for equal deductions.")]
  let excluded := regionalRow (applies && reducedRevenueYear x.firstFiscalYear)
     "Exclude receipts under §§6051.7 and 6201.7 during fiscal years 2008–09 through 2014–15."
  if district then ⟨key,[first,method,revision,correct,
    [clause applies False (.deadline ⟨x.firstFiscalYear,6,1⟩),
     clause (applies && x.budgetActOn.valid) False (.deadline (plusDays 30 x.budgetActOn)),
     clause applies False (.instruction "Notify districts first of anticipated and then of actual assessments.")],
    regionalRow (applies && x.districtOperativeDuringYear) "Estimate this year's assessment using weighted revenues.",
    quarterly,excluded]⟩
  else ⟨key,[first,method,revision,correct,quarterly,excluded]⟩
def costShareExample (district : Bool) : CommissionBudget :=
  ⟨2025,if district then .district else .county,true,100000,⟨2025,6,27⟩,
    some 120000,true,true,some ⟨2025,8,1⟩,⟨2025,8,31⟩,4000,4200,true,false,
    [⟨250000,0,2500⟩],[⟨500000,0,5000⟩],4⟩
theorem district_weights_and_cost_correction :
    let x := costShareExample true
    revisionAllowed x ∧ ¬revisionAllowed {x with financeNotifiesChairOn := some ⟨2025,8,2⟩} ∧
    claimAt (decidePlan (serviceCostRows "7273" true x)) 6 0 = some (.enacted (.cents 14950)) ∧
    allowedLocalPrep (localPrepExample true) true = some 18000 := by decide +kernel
end TaxLaw.StateProcedureLaw
