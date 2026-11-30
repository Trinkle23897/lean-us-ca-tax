import TaxLaw.ExchangePremiumMonths

namespace TaxLaw.IncomeDeductionsLaw
open Lean TaxCode.Individual

structure FamilyMemberIncome where
  requiredToFile : Bool
  agi : Int
  excluded911 : Nat
  exemptInterest : Nat
  nontaxableSocialSecurity : Nat
  deriving Repr, ToJson, FromJson

def familyMemberContribution (i : FamilyMemberIncome) : Int :=
  if i.requiredToFile then i.agi + i.excluded911 + i.exemptInterest + i.nontaxableSocialSecurity
  else 0

structure ExchangeYear where
  region : Marketplace.PovertyRegion
  dependents : List FamilyMemberIncome
  months : List CreditMonth
  marketplaceGoodFaithEstimateAtLeastFPL : Bool
  legallyPresentButStatusBarsMedicaid : Bool
  approvedSeparateException : Bool
  oneTaxFamilyMonthlyMethodAndAllocationsVerified : Bool
  deriving Repr, ToJson, FromJson

def familyCount (h : Household) := h.persons + h.dependents.length
def loneTaxpayer (h : Household) := h.filing == .single && h.dependents.isEmpty
def familyPolicy (y : ExchangeYear) : Marketplace.Policy :=
  let premiums := y.months.map fun m =>
    Marketplace.Premium.mk (grossQualifiedPremium m) m.grossSilver1095A false m.advance
  ⟨y.region,premiums,(y.dependents.map familyMemberContribution).sum,
   y.marketplaceGoodFaithEstimateAtLeastFPL,y.legallyPresentButStatusBarsMedicaid,
   y.approvedSeparateException,y.oneTaxFamilyMonthlyMethodAndAllocationsVerified⟩

def validExchangeYear (y : ExchangeYear) (h : Household) :=
  Marketplace.acceptedPolicy (familyPolicy y) && y.dependents.length == h.dependents.length &&
    y.months.all (fun m => validateCreditMonth (loneTaxpayer h) (familyCount h) m &&
      (!m.oneSpouseDisqualifiedAndNoLawfulDependent || h.filing == .mfj))

def entitled2025 (y : ExchangeYear) (h : Household) (spouseDependent : Bool) (income : Nat) :=
  !h.canBeClaimedAsDependent && !spouseDependent && (h.filing != .mfs || y.approvedSeparateException) &&
    !Marketplace.needsException (familyPolicy y) income (Marketplace.poverty y.region (familyCount h))

def payBack (totalAdvance credit increment : Nat) (limit : Option Nat) :=
  let over := totalAdvance-credit
  match limit with
  | none => over
  | some top => min over (top+increment)

theorem no_credit_and_repayment_together (a c s : Nat) (l : Option Nat) :
    payBack a c s l ≤ a - c ∧ (0 < payBack a c s l → c - a = 0) := by
  cases l <;> simp only [payBack] <;> omega

theorem adjustment_only_above_table_limit (a c i n : Nat) :
    payBack a c i (some n) - payBack a c 0 (some n) = min i (a-c-n) := by
  simp only [payBack, Nat.add_zero]
  omega

/-- §36B(e)(1)(B). Comparing modified household income to the modified
    poverty line cancels the reduced line *before* any rounding. -/
theorem poverty_comparison (income small full percent : Nat) (hs : 0 < small) :
    100 * (income * small) ≤ percent * full * small ↔ 100 * income ≤ percent * full := by
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right_iff hs

structure CreditCalculation where
  lines : Marketplace.Monthly
  worksheetB : Nat
  excessTax : Nat
  deriving DecidableEq, Repr, ToJson

def premiumLines (y : ExchangeYear) (h : Household) (other : Bool) (magi ss : Int) : CreditCalculation :=
  let w := Marketplace.worksheet (familyPolicy y) h other magi ss
  let eligible := entitled2025 y h other w.householdIncome
  let effects := y.months.map fun m =>
    let credit := eligibleCredit w.householdIncome w.contributionEach (loneTaxpayer h) eligible m
    (credit,extraRepaymentRoom w.contributionEach credit m)
  let credits := effects.map Prod.fst
  let extra := (effects.map Prod.snd).sum
  let allExcluded := y.months.any (·.nonlawfulEnrolled > 0) &&
    !y.months.any (fun m => m.throughExchangeAndQHP && m.lawfulPresentAndExpectedForPeriod)
  let limit := if allExcluded then none else w.repaymentCap
  ⟨{w with allowedEach := credits, repaymentCap := limit},extra,
    payBack w.totalAdvanced credits.sum extra limit⟩

def reconciledHealth (c : CreditCalculation) : Personal.Health :=
  let credit := c.lines.allowedEach.sum
  ⟨credit,c.excessTax,(credit - c.lines.totalAdvanced : Nat)⟩
def exchangeMethod (y : ExchangeYear) : Personal.PremiumMethod :=
  fun x h magi ss => reconciledHealth (premiumLines y h x.base.california.spouseDependent magi ss)

structure ExchangeReturn where
  individual : Personal.Input
  year : ExchangeYear
  deriving Repr, ToJson, FromJson

structure PremiumBill where
  computation : CreditCalculation
  netRefundable : Nat
  usAGI : Int
  stateAGI : Int
  federalTax : Int
  stateTax : Int
  total : Int
  deriving Repr, ToJson, DecidableEq

def exchangeTax (r : ExchangeReturn) : Option PremiumBill := do
  let x := r.individual
  let a ← (Personal.prepare x).toOption
  let h := withScheduleCQbi a.h
  guard (validExchangeYear r.year h && h.marketplacePremium == 0 && h.benchmarkPremium == 0 &&
    x.credits.premiumAdvances == 0 && h.medicalExpenses == 0 && h.seIncome == 0 &&
    x.selfEmployment?.isNone && !h.canBeClaimedAsDependent &&
    (h.filing != .mfs || r.year.approvedSeparateException))
  let agi := Personal.agiSteps x h
  let c := premiumLines r.year h a.state.spouseDependent agi.agi agi.ss
  let u ← (Personal.calculateWith (exchangeMethod r.year) x).toOption
  let lines := u.federal.audit.health
  guard (u.federal.line.ptc == c.lines.allowedEach.sum && lines.repayment == c.excessTax)
  return ⟨c,lines.netCredit.toNat,u.federal.line.agi,u.california.worldAGI,
          u.federal.line.netTax,u.california.netTax,u.netTax⟩

theorem isolated_premium_calculation (r : Personal.Input) (p : Personal.Prepared) (y : ExchangeYear) (b : Bool) :
    (Personal.finish r p (Personal.federalWith (exchangeMethod y) r p b)).california =
      (Personal.finish r p (Personal.federal r p b)).california := rfl

def regularExchange (gross silver advance : Nat) : CreditMonth :=
  ⟨gross,0,0,0,silver,advance,0,0,.marketplace silver,false,false,
    true,false,true,true,true,false,[],none⟩
def threeCredited : CreditMonth :=
  {(regularExchange 1000 1200 953) with
    nonlawfulEnrolled := 1, attributablePremium := 200, benchmarks := .marketplace 900}

/-- Use the printed 1095-A and the coverage-family change in the example
    accompanying Worksheet B of Pub. 974 (2025). The two eligible dependents
    after August have a $400 benchmark, giving $42 a month on Form 8962. -/
def exchangeFamily : ExchangeReturn :=
  let h := {California.Examples.worker with
    filing := .hoh, wages := 85800, dependents := [{age := 4},{age := 7},{age := 12}]}
  let months := List.replicate 3 threeCredited ++ List.replicate 5 (regularExchange 800 900 653) ++
    List.replicate 4 (regularExchange 800 400 153)
  ⟨ResidencyFlow.blank h .resident,⟨.continental,List.replicate 3 ⟨false,0,0,0,0⟩,months,false,false,false,true⟩⟩

theorem mixed_coverage_adjustment :
    let x := exchangeFamily
    let c := premiumLines x.year x.individual.base.household false 85800 0
    c.lines.contributionEach = 358 ∧ c.lines.repaymentCap = some 1950 ∧
    c.worksheetB = 900 ∧ c.lines.totalAdvanced = 6736 ∧
    c.lines.allowedEach.sum = 4504 ∧ c.excessTax = 2232 ∧
    payBack c.lines.totalAdvanced 4336 c.worksheetB c.lines.repaymentCap = 2400 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
