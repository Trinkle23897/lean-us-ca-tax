import TaxLaw.QualifiedHousingAndServices

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open International (Employee25 Return2555)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
structure ResidentOverseasWages where
  work : EarnedAbroad
  domesticServices : Nat
  medicareTotal : Nat
  foreignTax : Nat
  regularHistory : International.HistoryFTC
  amtHistory : International.HistoryFTC
  wageOnlySingleUSCitizenFullYearCaliforniaResidentOneCountry : Bool
  deriving Repr, ToJson, FromJson
structure TaxOnOverseasWages where
  schedule : Option Return2555
  blockedFTC : Nat
  regularFTC : International.CreditYear
  amtFTC : International.CreditYear
  stackedRegular : Int
  tentativeBeforeCredit : Int
  tax : InvestorTaxes
  deriving Repr, DecidableEq, ToJson
def bothForeignWageTaxes (q : ResidentOverseasWages) : Option TaxOnOverseasWages := do
  let x := q.work
  let elected := x.housingElection.chose || x.servicesElection.chose
  guard (q.wageOnlySingleUSCitizenFullYearCaliforniaResidentOneCountry &&
    x.earnedIncomeExpensesLocalityAnd2024LimitVerified && !x.marriedSeparateOrCommunityEarnings &&
    x.priorYearAdditionalEligibleExclusion == 0 && (!elected || approvedAbroad x) &&
    x.payments.all (fun c => c.serviceYear == 2025 && c.source == .employee &&
       c.foreignSourceInEligiblePeriod && !c.prohibitedPeriod))
  let foreign := (x.payments.map (·.amount)).sum
  let claim := if elected then some (formEntries x) else none
  let v : Employee25 := ⟨foreign,q.domesticServices,q.medicareTotal,claim,q.foreignTax,q.regularHistory,q.amtHistory,true⟩
  let r ← (International.payCitizen v).toOption
  guard (r.reduction1116 == x.allocableForeignTaxToExcludedIncome)
  return ⟨r.schedule,r.reduction1116,r.regular,r.minimum,r.owner.federal.line.regularTax,
           r.owner.federal.audit.grossTentative,investorTaxLines r.owner⟩
def bothWagesRule (k : String) (x : ResidentOverseasWages) : Option (Resolution TaxOnOverseasWages) :=
  if ["US:911","US:901","US:904","17024.5"].contains k then
    (bothForeignWageTaxes x).map (fun v => .onlyWhen true v v) else none
theorem bothWages_cases (k : String) (x : ResidentOverseasWages) (v : TaxOnOverseasWages) :
    resolve (bothWagesRule k) x = some v ↔ permits (bothWagesRule k) x v :=
  prescribed_effect _ _ _
def foreignWageElection (choose : Bool) : ResidentOverseasWages :=
  let e := International.employee
  let x := costAndPay 330
  let base := if choose then x else
    {x with
      servicesElection := ⟨false,none,false⟩,housingElection := ⟨false,none,false⟩,
      stacking := none,allocableForeignTaxToExcludedIncome := 0}
  ⟨base,e.servicesInUS,e.medicareCoveredTotal,e.qualifyingForeignTax,e.regularLedger,e.minimumLedger,true⟩
def electionAndAGI (choose : Bool) :=
  (bothForeignWageTaxes (foreignWageElection choose)).map (fun r => (r.blockedFTC,r.tax.federalAGI,r.tax.californiaAGI))
set_option maxRecDepth 100000 in
theorem reincluded_wages_and_blocked_credit :
    electionAndAGI true = some (37050,91800,240000) ∧
    electionAndAGI false = some (0,240000,240000) := by constructor <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
