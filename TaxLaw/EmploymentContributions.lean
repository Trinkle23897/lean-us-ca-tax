import TaxLaw.PayrollCollections

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def payInCents (applies : Bool) (n : Nat) := clause applies False (CreditEffect.cents n)

structure AnnualFicaWages where
  socialDollars : Nat
  medicalDollars : Nat
  foreignOnlySocial : Nat
  foreignOnlyMedical : Nat
  deriving Repr, ToJson, FromJson

structure ContributingEmployee where
  filing : TaxCode.Individual.Filing
  first : AnnualFicaWages
  spouse : Option AnnualFicaWages
  coverageAndTreatiesVerified : Bool
  deriving Repr, ToJson, FromJson

def assessWorker (x : AnnualFicaWages) : Wages.W2 :=
  ⟨min 176100 (x.socialDollars-x.foreignOnlySocial),x.medicalDollars-x.foreignOnlyMedical⟩

def workerFicaRows (x : ContributingEmployee) : CreditRows :=
  let people := x.first :: x.spouse.toList
  let f := x.filing
  let ok := x.coverageAndTreatiesVerified && x.spouse.isSome == (f == .mfj) &&
    people.all (fun w => w.foreignOnlyMedical ≤ w.medicalDollars && w.foreignOnlySocial ≤ w.socialDollars &&
      w.socialDollars-w.foreignOnlySocial ≤ w.medicalDollars-w.foreignOnlyMedical)
  let bases := people.map assessWorker
  let total := (bases.map (·.medicare)).sum
  [[payInCents ok ((bases.map (fun w => Payroll.tax w.oasdi 620)).sum),rateWhen ok 620,
    requireReview (!ok) "Check actual covered wages separately for each recipient and totalization agreement"],
   [payInCents ok ((bases.map (fun w => Payroll.tax w.medicare 145)).sum),rateWhen ok 145],
   [payInCents ok (Payroll.excess f total),rateWhen ok 90],
   [money (f == .mfj) 250000],
   [money (f == .mfs) 125000],
   [money (f != .mfj && f != .mfs) 200000],
   [money ok ((people.map (·.foreignOnlyMedical)).sum),money ok ((people.map (·.foreignOnlySocial)).sum),
    note ok "Remove pay subject exclusively to a foreign system under an effective agreement"]]

def employeeCollectionRows (x : ServiceCollection) : CreditRows :=
  let p := x.pay
  let required := requiredCollection x
  let ok := required.isSome
  let collected := required.getD 0
  let regular := regularForService p
  let extra := additionalForService p
  let tip := tipsLedger x.kind
  let reported := ok && tip.any (·.written6053)
  let estimated := reported && tip.any (·.estimatedUnderRegulations)
  let deadline := (tip.map tipDeadline).getD ⟨2025,1,1⟩
  let insurance := ok && match x.kind with | .formerEmployeeGroupTerm => true | _ => false
  let transferred := ok && match x.kind with | .transferredInternational => true | _ => false
  let uncollected := collected-regular-x.actualMedicalSurchargeCollected
  [[payInCents ok collected,requireReview (!ok) "Confirm applicable wage bases and control of funds",
    note ok "Advance deductions permitted for covered domestic, nonbusiness, homework, farm and tip thresholds"],
   [payInCents ok collected,note ok "Employer owes required deduction and has payment indemnity"],
   [clause reported False (.date deadline),payInCents reported collected],
   [payInCents reported ((tip.map timelyTipFunds).getD 0)],
   [note estimated "Authorized annual estimate procedure"],
   [payInCents estimated ((tip.map (·.estimatedCents)).getD 0)],
   [note estimated "Use the authorized estimate when paying wages"],
   [clause estimated False (.date deadline),note estimated "Adjust actual reported tips through this deadline"],
   [payInCents (ok && tip.isSome) (regular-collected),
    note (ok && tip.isSome) "Worker pays uncollected tax including any additional tax due on return"],
   [note insurance "Coverage after employment"],
   [payInCents insurance 0],
   [note insurance "Separately report on the wage statement"],
   [payInCents insurance (medicalForService p)],
   [payInCents insurance regular],
   [payInCents insurance regular,note insurance "Employee pays, including return-level additional tax if due"],
   [note insurance "Only group-term life insurance wage portion"],
   [payInCents insurance (medicalForService p)],
   [note insurance "No remaining employment relationship during this coverage"],
   [note transferred "Covered international organization transfer under §3121(y)"],
   [payInCents transferred 0],
   [note transferred "Federal agency head separately reports"],
   [payInCents transferred (medicalForService p)],
   [payInCents transferred regular],
   [payInCents transferred regular,note transferred "Employee pays including additional tax when due"],
   [money true 200000,payInCents ok extra,note true "Collection threshold per employer and individual"],
   [payInCents ok (extra-x.actualMedicalSurchargeCollected),
    note ok "Determine actual remaining liability on Form 8959 using filing status"],
   [payInCents ok (uncollected-x.employeeLaterPaidForOmission),
    note (uncollected > 0) "Abate employer collection to extent employee paid, preserving applicable penalties"]]

def employerPeriodRows (x : EmployerTaxPeriod) : CreditRows :=
  let a := periodEmployerClaim x
  let ok := a.isSome
  let result := a.getD ⟨0,0,0,0,0,0,0⟩
  let taxExempt := ok && x.exempt501cAnd501a
  let vet := taxExempt && x.veterans.isSome
  let available := ok && x.researchFiled.any (fun f => ExpenseLaw.availableIn ⟨f,x.periodEnd,0,0,0⟩)
  let jobs := (x.veterans.map (·.employees)).getD []
  let count := (jobs.filter (fun j => exemptVeteranWages j > 0)).length
  [[payInCents ok result.social,rateWhen ok 620,
    requireReview (!ok) "Verify all employer wage bases, date, exempt status and separate credit claims"],
   [payInCents ok result.medical,rateWhen ok 145],
   [countWhen ok ((x.bases.filter (·.exclusivelyForeignByAgreement)).length)],
   [note true "Former subsection (d) repealed"],
   [payInCents vet result.exemptRefund,payInCents vet result.exemptRepayment,
    note vet "Separate cumulative Form 5884-C refund or amount due"],
   [payInCents vet result.social],
   [payInCents vet ((x.veterans.map earnedVeteranCredit).getD 0)],
   [rateWhen vet 2600],
   [rateWhen vet 1625],
   [money vet ((jobs.map exemptVeteranWages).sum),note vet "Only exempt-function wage periods"],
   [countWhen vet 1,note vet "Service year begins when this worker starts"],
   [note vet "Verify employer and veteran"],
   [note taxExempt "§501(c) organization exempt under §501(a)"],
   [countWhen vet count],
   [payInCents (ok && x.researchFiled.isSome) x.researchBalanceCents],
   [payInCents available result.researchAgainstSocial,money available 250000],
   [payInCents available result.researchAgainstMedical],
   [payInCents available result.social,payInCents available result.medical],
   [payInCents ok result.carryResearch,note available "Carry excess to succeeding quarter"],
   [payInCents available (result.social+result.medical),
    note available "Payroll credit does not reduce the chapter 1 deduction for these employer taxes"]]

def owesMedical : ContributingEmployee := ⟨.mfs,⟨180000,180000,0,0⟩,none,true⟩

inductive EmploymentTaxQuestion where
  | annualEmployee (x : ContributingEmployee)
  | collectInEmployment (x : ServiceCollection)
  | employerTax (x : EmployerTaxPeriod)
  deriving Repr, ToJson, FromJson

def contributionPlan : EmploymentTaxQuestion → Plan CreditEffect
  | .annualEmployee x => ⟨"US:3101",workerFicaRows x⟩
  | .collectInEmployment x => ⟨"US:3102",employeeCollectionRows x⟩
  | .employerTax x => ⟨"US:3111",employerPeriodRows x⟩

abbrev payrollContributionsRule := readPlan contributionPlan
theorem payrollContributions_cases (k : String) (x : EmploymentTaxQuestion) (v : Judgments CreditEffect) :
    resolve (payrollContributionsRule k) x = some v ↔ permits (payrollContributionsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
