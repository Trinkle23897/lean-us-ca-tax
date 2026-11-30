import TaxLaw.ExpenseVouchers
import TaxLaw.PolicyExpenseReading
import TaxLaw.GoodwillReading
import TaxLaw.BusinessJointBooks
import TaxLaw.InterestReturn

namespace TaxLaw.BusinessCreditsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- Gross business profit precedes these entries. Use different
    gain bases for California when required. In the interest
    profile, the current amount must agree with the insurance
    account's allowed interest pool, if one is furnished. Its
    depreciation adjustment excludes the §197 deduction below. -/
structure AnnualCosts where
  amortization : List IntangibleLot := []
  differentStateBasis : Option (List IntangibleLot) := none
  insurance : Option InsuranceAccount := none
  receipts : List BusinessVoucher := []
  interest : Interest.Expense
  noOtherTimingBasisLossAMTOrStateDifferences : Bool
  deriving Repr, ToJson, FromJson

structure AnnualWriteoffs where
  amortized : Nat
  noninterestPolicies : Nat
  travelMealsAndOther : Nat
  debt : Nat
  deriving Repr, DecidableEq, ToJson

def AnnualWriteoffs.noninterest (x : AnnualWriteoffs) :=
  x.amortized+x.noninterestPolicies+x.travelMealsAndOther
def AnnualWriteoffs.total (x : AnnualWriteoffs) := x.noninterest+x.debt

def qualifiedWriteoffs (ca : Bool) (x : AnnualCosts) : Option AnnualWriteoffs := do
  guard (x.noOtherTimingBasisLossAMTOrStateDifferences && x.interest.aggregatedAndOtherwiseDeductibleSameAMT &&
    x.receipts.all (·.year == 2025) && x.differentStateBasis.all (fun items => items.length == x.amortization.length))
  let rights := if ca then x.differentStateBasis.getD x.amortization else x.amortization
  let results ← rights.mapM amortizeBusinessRight
  guard (results.all (fun r => r.realizedGain+r.lossReleased == 0))
  let amortized := (results.map (fun r => r.regular2025+r.relatedOnlyRecovery)).sum
  let policies ← x.insurance.mapM insuranceDeduction
  let other ← match policies with
    | none => pure 0
    | some q => do
      let net := q.interestBaseCents-q.deniedOnOtherCashCents
      guard (Payroll.dollars net == x.interest.interest)
      pure (Payroll.dollars (q.allowedCents-net))
  let permitted ← x.receipts.mapM (costAfter274 ca)
  return ⟨amortized,other,permitted.sum,x.interest.interest⟩

inductive OrdinaryExpenseFiling where
  | cCompany (firm : Corp.Corporation2025) (threshold : Threshold) (credits : CreditSchedule) (costs : AnnualCosts)
  | proprietor (income : TaxLaw.Return) (profitBeforeExpenses receipts : Nat) (costs : AnnualCosts)
  deriving Repr, ToJson, FromJson

def costAccount : OrdinaryExpenseFiling → AnnualCosts
  | .cCompany _ _ _ costs | .proprietor _ _ _ costs => costs

structure ExpenseFilingResult where
  federal : AnnualWriteoffs
  california : AnnualWriteoffs
  businessInterest : Interest.BusinessAmounts
  incomeTaxes : JointCreditResult
  deriving Repr, DecidableEq, ToJson

def prepareExpenseReturn (q : OrdinaryExpenseFiling) : Option ExpenseFilingResult := do
  let x := costAccount q
  let us ← qualifiedWriteoffs false x
  let ca ← qualifiedWriteoffs true x
  let profile := x.interest
  let e := {profile with
    deductedDepreciationAmortizationDepletion := profile.deductedDepreciationAmortizationDepletion+us.amortized}
  match q with
  | .cCompany firm threshold credits _ =>
    guard (firm.nonbusinessHere == 0 && firm.nonbusinessElsewhere == 0 &&
      firm.state.solicitation.isNone && firm.us.retained.isNone && !firm.us.group.foreignParented &&
      firm.us.erosion.benefits == 0 && x.insurance.all (fun c => !c.subchapterL && !c.partnershipOrS))
    let claims ← verifiedIssues credits
    let tentative := Interest.deductCompany firm us.noninterest ca.total
    let state ← (Corp.calculate tentative).toOption
    let before := tentative.operatingProfit+tentative.federalAdjustment-state.caTaxDeductibleFederally +
      deductionRestoredToIncome claims+grossFuelInclusion claims
    let b ← (Interest.checkBusiness (Interest.debtFacts .c before e)).toOption
    let us := {us with debt := b.federalAllowed}
    let net := Interest.deductCompany firm us.total ca.total
    let filing ← fileBusinessReturn (.company net threshold credits)
    return ⟨us,ca,b,filing⟩
  | .proprietor r profit receipts _ =>
    let i := r.income
    let h := i.base.household
    let c := i.base.california
    guard (h.filing == .single && h.seIncome == 0 && h.qbi == 0 && r.business.isNone &&
      c.residence.source?.isNone && c.preferences.business.isNone && i.selfEmployment?.isNone &&
      i.investmentLoan?.isNone && i.businessDeduction?.isNone && i.child.isNone && e.incomeIncluded == 0 &&
      receipts ≥ profit && max us.total ca.total ≤ profit &&
      x.insurance.all (fun a => !a.subchapterL && !a.partnershipOrS &&
        a.contracts.all (fun p => p.heldByNaturalPerson && !attributedContract p)))
    let tentative := {h with seIncome := (profit:Int)-us.total}
    let before := (profit:Int)-us.noninterest-TaxCode.Individual.A.halfSeTax tentative
    let b ← (Interest.checkBusiness (Interest.debtFacts .individual before e)).toOption
    let us := {us with debt := b.federalAllowed}
    guard (us.total ≤ profit)
    let adjusted := {h with seIncome := (profit:Int)-us.total}
    let prefs := {c.preferences with
      business := some ⟨receipts,(profit:Int)-ca.total-TaxCode.Individual.A.halfSeTax adjusted,0⟩}
    let state := {c with
      preferences := prefs, adjustments := Interest.stateChange c.adjustments ((us.total:Int)-ca.total)}
    let posted := {i with base := {i.base with household := adjusted,california := state}}
    let filing ← fileBusinessReturn (.owner {r with income := posted} false ⟨[],[],[],true⟩)
    return ⟨us,ca,b,filing⟩

def ordinaryCostsJointRule (k : String) (q : OrdinaryExpenseFiling) : Option (Resolution ExpenseFilingResult) := do
  let x := costAccount q
  guard ((k == "US:197" && !x.amortization.isEmpty) || (k == "US:264" && x.insurance.isSome) ||
    (k == "US:274" && !x.receipts.isEmpty))
  let v ← prepareExpenseReturn q
  return .onlyWhen true v v

theorem ordinaryCostsJoint_exact (k : String) (q : OrdinaryExpenseFiling) (v : ExpenseFilingResult) :
    resolve (ordinaryCostsJointRule k) q = some v ↔ permits (ordinaryCostsJointRule k) q v :=
  prescribed_effect _ _ _

def shortCostsProfile (interest : Nat) : Interest.Expense :=
  ⟨2022,List.replicate 3 ⟨12,280000,0⟩,false,interest,0,0,0,0,0,true⟩
def companyExpensesExample : OrdinaryExpenseFiling :=
  let q := AnnualCosts.mk [rightsPurchase false] none (some (borrowingExample 2000))
    [workerCanteen 2025 .ordinary] (shortCostsProfile 9000) true
  .cCompany Cases.company .standard ⟨[],[],[],true⟩ q

def ownerExpensesExample (separated : Bool) : OrdinaryExpenseFiling :=
  let state := {rightsPurchase false with basis := 90000}
  let q := AnnualCosts.mk [rightsPurchase false] (some [state]) none
    [verifiedVoucher (.hospitality (hospitalityTicket separated))] (shortCostsProfile 0) true
  .proprietor {income := Cases.baseline,payments := some Cases.onTime} 100000 280000 q

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

theorem company_tax_after_workplace_costs :
    (prepareExpenseReturn companyExpensesExample).map
      (fun d => (d.federal.total,d.california.total,d.incomeTaxes.usNetTax,d.incomeTaxes.caNetTax)) =
        some (20650,21100,15199,6975) :=
  by decide +kernel

theorem proprietor_allocation_and_state_basis :
    (prepareExpenseReturn (ownerExpensesExample true)).map
      (fun d => (d.federal.total,d.california.total,d.incomeTaxes.owner.any (·.settlement.isSome))) =
        some (11050,5650,true) ∧
    (prepareExpenseReturn (ownerExpensesExample false)).map
      (fun d => (d.federal.total,d.california.total)) = some (11000,5650) :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
