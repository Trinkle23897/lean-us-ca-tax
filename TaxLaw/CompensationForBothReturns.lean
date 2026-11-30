import TaxLaw.ContingentAwardsReading

namespace TaxLaw.CorporateEarningsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure AnnualParachute where
  agreement : ParachutePackage
  employee : Personal.Input
  company : Corp.Corporation2025
  regularFederalWithheldCents : Nat
  -- Same current year of income and deduction. One employer,
  -- cash wages and 2025 CA resident. Enter the payroll bases
  -- separately if different. No §162(m) or competing employer
  -- limits. Additional withholding under §4999 fully remitted.
  currentCashWagesAndDeductionsAndWithholdingVerified : Bool
  deriving Repr, FromJson, ToJson
structure ParachuteTaxLines where
  cashWagesAdded : Nat
  threeTimesTestReached : Bool
  excessThisYearCents : Nat
  deductibleThisYear : Nat
  schedule2Line17k : Nat
  addedToBox2Cents : Nat
  employee : InvestorTaxes
  federalAfterWithholding : Int
  employer : CompanyTaxes
  deriving DecidableEq, Repr, ToJson
def regularWages280G (x : ChangeAward) :=
  cashOnChange x && x.asWages3401 && x.considerationPaid == 0 && x.plan == .none &&
  x.received.year ≥ 2025 && x.expectedPaymentBP == 10000 &&
    match x.acceleration with | .serviceOnly _ => false | _ => true
def annualParachuteReturns (x : AnnualParachute) : Option ParachuteTaxLines := do
  let s := x.agreement
  let e := x.employee
  let h := e.base.household
  guard (x.currentCashWagesAndDeductionsAndWithholdingVerified && s.payee.capacity == .employee &&
    s.firm.memberBefore.domestic && !s.firm.exemptBeforeAndAfterUnderQ5 && Payout.commonC x.company &&
    s.awards.all regularWages280G && e.base.california.residence.source?.isNone &&
    e.selfEmployment?.isNone && h.seIncome == 0 && e.child.isNone && e.option.isNone && !Personal.has2555 e)
  let a ← parachuteAccount s
  let current := s.awards.filter (fun p => p.received.year == 2025)
  let wages := (current.map grossAward).sum
  let denied := roundDollars (deductionDeniedIn 2025 a)
  guard (denied ≤ wages)
  let deductible := wages-denied
  let (extra,withheld) := exciseOnCalendar 2025 a
  let schedule := (extra+50)/100
  let worker := {e with base := {e.base with household := {h with wages := h.wages+wages}}}
  let ordinary ← (Personal.calculate worker).toOption
  let taxes := investorTaxLines (Remuneration.schedule2 ordinary schedule)
  let company ← (Corp.calculate (Interest.deductCompany x.company deductible deductible)).toOption
  let federalCredit := (withheld+x.regularFederalWithheldCents+50)/100
  return ⟨wages,a.cliffReached,roundDollars (100*deductionDeniedIn 2025 a),deductible,
    schedule,withheld,taxes,taxes.federalTax-federalCredit,companyTaxLines company⟩
def paidBonusesRule (k : String) (x : AnnualParachute) : Option (Resolution ParachuteTaxLines) :=
  if ["US:280G","US:4999","24349.2"].contains k then
    (annualParachuteReturns x).map (fun v => .onlyWhen true v v) else none
theorem paidBonuses_cases (k : String) (q : AnnualParachute) (r : ParachuteTaxLines) :
    resolve (paidBonusesRule k) q = some r ↔ permits (paidBonusesRule k) q r :=
  prescribed_effect _ _ _

def wageEmployer (award : ParachutePackage) : AnnualParachute :=
  ⟨award,Payout.ordinaryOwner 100000 false 0 0,(Severance.fired 0).employer,8000000,true⟩
def payrollConsequences (n : Nat) :=
  (annualParachuteReturns (wageEmployer (twoBonuses n))).map (fun v =>
    ((v.employee.federalAGI,v.employee.californiaAGI,v.schedule2Line17k,v.addedToBox2Cents),
      (v.deductibleThisYear,v.employer.californiaTax,v.employer.federalTax)))
set_option maxRecDepth 130000 in
set_option maxHeartbeats 12000000 in
theorem one_dollar_bonus_changes_both_returns :
    payrollConsequences 102374 = some ((402374,402374,0,0),(302374,21890,47405)) ∧
    payrollConsequences 102375 = some ((402375,402375,40475,4047500),(100000,39780,86146)) :=
  by constructor <;> decide +kernel

def sameAsSinglePayment (n : Nat) : Bool :=
  let x := Severance.fired n
  let old := (Severance.calculate x).toOption
  let s := {twoBonuses 0 with awards := [contingentBonus n]}
  let recent := annualParachuteReturns ⟨s,x.employee,x.employer,0,true⟩
  old.any fun o => recent.any fun r =>
    (r.employer == companyTaxLines o.company) && (r.employee == investorTaxLines o.owner) &&
    r.excessThisYearCents == o.excessCents && r.addedToBox2Cents == o.withheld4999Cents
set_option maxRecDepth 130000 in
set_option maxHeartbeats 18000000 in
theorem same_answers_as_immediate_cash :
    sameAsSinglePayment 299999 = true ∧ sameAsSinglePayment 300000 = true :=
  by constructor <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
