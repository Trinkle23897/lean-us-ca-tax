import TaxLaw.StatutoryCheck
import TaxLaw.ResearchCosts
import TaxLaw.BuiltIn
import TaxLaw.InterestRules
import TaxLaw.CheckCorporateHistoricDates

namespace TaxLaw.CheckStateEnterprise
open Lean StatutoryCheck
open California (Date)

inductive ExpenseQuery where
  | stateMember (livesInDistrict : Bool)
  | employmentCredit
  | research (facts : Research.Offset) (currentlyDeductible : Nat)
  deriving Repr, ToJson, FromJson

inductive Treatment where
  | deemTaxHome (districtResidence : Bool) (canUse162h : Bool)
  | noDisallowanceUnder280Ca
  | coordinated (credit deductionReduction capitalReduction : Nat)
  deriving Repr, ToJson, DecidableEq

def determine : ExpenseQuery → Outcome Treatment
  | .stateMember home => .ordinary (.deemTaxHome home false)
  | .employmentCredit => .ordinary .noDisallowanceUnder280Ca
  | .research x expense =>
    let value := Research.coordinate 1230 x
    let denied := min value.reducesExpense expense
    .ordinary (.coordinated value.earned denied (value.reducesExpense - denied))

def Taxes (q : ExpenseQuery) (y : Outcome Treatment) : Prop :=
  match q with
  | .stateMember within => y = Outcome.ordinary (.deemTaxHome within false)
  | .employmentCredit => y = Outcome.ordinary .noDisallowanceUnder280Ca
  | .research x expense =>
    (x.timelyReducedCreditElection ∧
      y = Outcome.ordinary (.coordinated ((x.gross*877 + 500)/1000) 0 0)) ∨
    (¬x.timelyReducedCreditElection ∧ y = Outcome.ordinary (.coordinated x.gross (min expense x.gross) (x.gross-expense)))

theorem reduce_or_offset (q : ExpenseQuery) (y : Outcome Treatment) :
    determine q = y ↔ Taxes q y := by
  cases q with
  | stateMember h => exact eq_comm
  | employmentCredit => exact eq_comm
  | research x expense =>
    have r : (x.gross*8770+5000)/10000 = (x.gross*877+500)/1000 := by omega
    have splitCost : x.gross - min expense x.gross = x.gross - expense := by omega
    cases h : x.timelyReducedCreditElection <;>
      simp [determine,Taxes,Research.coordinate,h,r,Nat.min_comm x.gross,splitCost] <;> exact eq_comm

def personal := rule Taxes determine reduce_or_offset (.research ⟨10000,false⟩ 7000)

inductive Method where
  | capitalize | expense | defer (months : Nat)
  deriving Repr, ToJson, FromJson

structure Spending where
  businessResearch : Bool
  acquisitionOfLandOrDepreciableAsset : Bool
  mineralExploration : Bool
  noAscertainableUsefulLife : Bool
  method : Method
  amountAfterCredit : Nat
  monthsFromFirstBenefit : Nat
  deriving Repr, ToJson, FromJson

def schedule (s : Spending) (n : Option Nat) : Research.Schedule :=
  ⟨s.businessResearch,s.acquisitionOfLandOrDepreciableAsset || s.mineralExploration,
    false,s.amountAfterCredit,n,s.monthsFromFirstBenefit,0⟩

private def short : Outcome (Nat × Nat) := .needs "Verify the life test, election and minimum 60 months."

def deduct (s : Spending) : Outcome (Nat × Nat) :=
  if !Research.usable (schedule s none) then .outside else
  match s.method with
  | .capitalize => .ordinary (0, s.amountAfterCredit)
  | .expense => .ordinary (Research.track true (schedule s none))
  | .defer n =>
    if !s.noAscertainableUsefulLife || !Research.electionOK (schedule s (some n)) then short
    else .special (Research.track true (schedule s (some n)))

def Eligible (s : Spending) :=
  s.businessResearch ∧ ¬s.acquisitionOfLandOrDepreciableAsset ∧ ¬s.mineralExploration

def Costs (s : Spending) (y : Outcome (Nat × Nat)) :=
  (¬Eligible s ∧ y = .outside) ∨ (Eligible s ∧
    match s.method with
    | .capitalize => y = Outcome.ordinary (0,s.amountAfterCredit)
    | .expense => y = Outcome.ordinary (s.amountAfterCredit,0)
    | .defer n =>
      ((¬s.noAscertainableUsefulLife ∨ n < 60) ∧ y = short) ∨
      (s.noAscertainableUsefulLife ∧ 60 ≤ n ∧ ∃ taken remaining,
        taken = Research.recognized s.amountAfterCredit n s.monthsFromFirstBenefit ∧
        taken + remaining = s.amountAfterCredit ∧ y = .special (taken, remaining)))

theorem old_method (s : Spending) (y : Outcome (Nat × Nat)) : deduct s = y ↔ Costs s y := by
  have ok : Research.usable (schedule s none) = true ↔ Eligible s := by
    simp [Research.usable, schedule, Eligible]
  unfold Costs deduct
  rw [← ok]
  cases Research.usable (schedule s none)
  · simp
    exact eq_comm
  cases s.method with
  | capitalize =>
    simp
    exact eq_comm
  | expense => simp [Research.track,Research.accumulated,schedule] <;> try exact eq_comm
  | defer n =>
    have small : Research.recognized s.amountAfterCredit n s.monthsFromFirstBenefit ≤ s.amountAfterCredit := by
      unfold Research.recognized
      split <;> omega
    have rest (a : Nat) : Research.recognized s.amountAfterCredit n s.monthsFromFirstBenefit + a =
        s.amountAfterCredit ↔ a = s.amountAfterCredit - Research.recognized s.amountAfterCredit n s.monthsFromFirstBenefit := by omega
    simp [Research.electionOK, Research.track, Research.accumulated,schedule,rest]
    grind

def experimental := rule Costs deduct old_method ⟨true,false,false,true,.defer 60,25000,3⟩

open CheckCorporate.HistoricDates

def company (p : Project) : Outcome Result :=
  if p.home.isSome then .outside else operate (.placed p)

def Commercial (p : Project) (v : Outcome Result) :=
  (p.home ≠ none ∧ v = .outside) ∨ (p.home = none ∧ Terms (.placed p) v)

theorem commercial_agrees (p : Project) (v : Outcome Result) : company p = v ↔ Commercial p v := by
  cases h : p.home <;> simp [company,Commercial,h,← first_program] <;> try exact eq_comm

def historic := rule Commercial company commercial_agrees {home with home := none}

structure Profit where
  limits : SmallFirm.Limit
  financialCorporation : Bool
  federalSBefore2002StateCConvertedByChapter35 : Bool
  federalElectionEffective : Date
  deriving Repr, ToJson, FromJson

def basis (p : Profit) :=
  if p.federalSBefore2002StateCConvertedByChapter35 then
    {p.limits with start := p.federalElectionEffective} else p.limits

def dated (z : SmallFirm.Limit) :=
  z.sold.valid2025 && z.start.valid && (ISO.afterMonths z.start 120).valid

private def reconcile : Outcome SmallFirm.Special := .needs "Check the conversion or asset start and sale dates."

def taxable (p : Profit) : Outcome SmallFirm.Special :=
  let x := basis p
  if !dated x then reconcile else .ordinary (SmallFirm.gains true p.financialCorporation x)

def BuiltIn (p : Profit) (y : Outcome SmallFirm.Special) :=
  let x := basis p
  let rate := if p.financialCorporation then 1084 else 884
  let active := x.formerlyCOrTransferredCBasis && x.start.stamp ≤ x.sold.stamp &&
    (x.special593 || x.sold.stamp < (ISO.afterMonths x.start 120).stamp)
  let net := if active then x.builtInGainsWithCarry - x.recognizedBuiltInLoss else 0
  let gain := min x.taxableLimit (min net x.unrecognizedBalance)
  let loss := min gain x.usableCLoss
  let deferred := if x.start.stamp < 19941227 ∨ gain = x.taxableLimit then net-x.taxableLimit else 0
  (¬dated x ∧ y = reconcile) ∨ (dated x ∧
    y = Outcome.ordinary ⟨active,gain,loss,gain-loss,deferred, DRD.ratio rate 10000 (gain-loss)⟩)

theorem state_tax (p : Profit) (y : Outcome SmallFirm.Special) : taxable p = y ↔ BuiltIn p y := by
  have consumed (a b : Nat) : a-(a-b) = min a b := by omega
  have subject (a b : Nat) : a-min a b = a-b := by omega
  simp only [taxable,BuiltIn]
  generalize basis p = x
  simp only [subject, SmallFirm.gains, consumed]
  cases dated x <;> simp [SmallFirm.period, SmallFirm.cRate, Nat.min_comm x.taxableLimit] <;> exact eq_comm

def seventhYear : Profit :=
  ⟨⟨⟨2019,1,1⟩,⟨2025,2,1⟩,false,true,100000,20000,0,50000,0,2000⟩,false,false,⟨2019,1,1⟩⟩
def corporation := rule BuiltIn taxable state_tax seventhYear

theorem state_only :
    (SmallFirm.gains false false seventhYear.limits).imposed = 0 ∧
    (SmallFirm.gains true false seventhYear.limits).imposed = 1768 := by decide +kernel

private def incomeLimited (balance : Nat) : Profit :=
  {seventhYear with limits := {seventhYear.limits with
    unrecognizedBalance := balance, taxableLimit := 10000}}

theorem carry_requires_binding_income_limit :
    taxable (incomeLimited 5000) = .ordinary ⟨true, 5000, 0, 5000, 0, 442⟩ ∧
    taxable (incomeLimited 10000) = .ordinary ⟨true, 10000, 0, 10000, 10000, 884⟩ ∧
    taxable (incomeLimited 15000) = .ordinary ⟨true, 10000, 0, 10000, 10000, 884⟩ := by
  decide +kernel

structure Charges where
  allowableIgnoring163j : Nat
  apportionUnder25101Or25110 : Bool
  interestSubjectToFormula : Nat
  nonapportionedInterestAndGrossDividends : Nat
  dividendsDeductible24402And24411 : Nat
  foreignInvestmentExpense : Nat
  dividendDeductionBasisPoints : Nat
  deriving Repr, ToJson, FromJson

def inputs (p : Charges) : Interest.CorporateSource :=
  ⟨p.allowableIgnoring163j,p.apportionUnder25101Or25110,p.interestSubjectToFormula,
   p.nonapportionedInterestAndGrossDividends - p.dividendsDeductible24402And24411,
   p.foreignInvestmentExpense,p.dividendDeductionBasisPoints⟩

def balanced (p : Charges) :=
  p.dividendDeductionBasisPoints ≤ 10000 && p.foreignInvestmentExpense ≤ p.allowableIgnoring163j &&
  p.dividendsDeductible24402And24411 ≤ p.nonapportionedInterestAndGrossDividends

structure Allocated where
  apportionedBeforeForeignElection : Nat
  directBeforeForeignElection : Nat
  possibleForeignOffset : Nat
  deriving Repr, ToJson, DecidableEq

def allocate (p : Charges) : Outcome Allocated :=
  if !balanced p then .needs "Check dividend deduction and foreign investment allocation."
  else
    let (a,b,c) := Interest.domesticAndForeign (inputs p)
    if p.apportionUnder25101Or25110 then .special ⟨a,b,c⟩ else .ordinary ⟨p.allowableIgnoring163j,0,c⟩

def Deduction (p : Charges) (y : Outcome Allocated) :=
  let used := min (p.allowableIgnoring163j - p.interestSubjectToFormula)
    (p.nonapportionedInterestAndGrossDividends - p.dividendsDeductible24402And24411)
  let foreign := (p.foreignInvestmentExpense*p.dividendDeductionBasisPoints + 5000)/10000
  (¬balanced p ∧ y = .needs "Check dividend deduction and foreign investment allocation.") ∨
  (balanced p ∧ ((p.apportionUnder25101Or25110 ∧
     y = .special ⟨p.allowableIgnoring163j-used,used,foreign⟩) ∨
    (¬p.apportionUnder25101Or25110 ∧ y = Outcome.ordinary ⟨p.allowableIgnoring163j,0,foreign⟩)))

theorem allocate_once (p : Charges) (y : Outcome Allocated) :
    allocate p = y ↔ Deduction p y := by
  have domestic (e i d : Nat) :
      Interest.apportionedExpense e i d = e - Interest.directOffset e i d := by
    have := Interest.expense_offset e i d
    omega
  cases h : balanced p
  · simp [allocate,Deduction,h] <;> try exact eq_comm
  have cap : min p.dividendDeductionBasisPoints 10000 = p.dividendDeductionBasisPoints := by
    simp [balanced] at h
    omega
  cases a : p.apportionUnder25101Or25110 <;>
    simp [allocate,Deduction,h,Interest.domesticAndForeign,inputs,domestic,Interest.foreignOffset,
      Interest.directOffset,cap,a] <;> try exact eq_comm

def interest := rule Deduction allocate allocate_once ⟨10000,true,1500,7800,2300,500,7500⟩
end TaxLaw.CheckStateEnterprise
