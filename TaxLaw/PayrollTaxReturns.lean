import TaxLaw.PayrollStatements
import TaxLaw.HomeCreditsOnReturn
import TaxLaw.TwoPaychecks

namespace TaxLaw.BusinessCreditsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- Full calendar year, including part-year employment. Each worker
    has a portfolio of payroll evidence. Wages on the return can be
    absent or already agree. SALT and the payment schedule receive
    the same state withholding, avoiding a duplicate estimate. -/
structure WageHousehold where
  application : HomeCreditsReturn
  first : List WageJob
  spouse : List WageJob := []
  otherFederal : List SourcePayment := []
  otherStateWithholdingCents : Nat := 0
  taxableIncomeAndOtherClaimsReconciled : Bool
  deriving Repr, ToJson, FromJson

structure MatchedPayroll where
  first : List ReconciledW2
  spouse : List ReconciledW2
  tax31 : WithholdingLedger
  line25cMedical : Nat
  expectedCumulativeMedical : Nat
  returnFacts : HomeCreditsReturn
  deriving Repr, ToJson

def noWageDeposits : SALT.Ledger :=
  ⟨true,0,[],0,0,none,.income,0,0,none,0⟩

/-- Extra medical withholding goes to Form 1040 line 25c through
    Form 8959. Keep it outside the chapter 24 ledger and keep the
    employer-only refund outside both tax returns. -/
def matchedWageReturn (x : WageHousehold) : Option MatchedPayroll := do
  let i := x.application.income
  let h := i.base.household
  let joint := h.filing == .mfj
  guard (x.taxableIncomeAndOtherClaimsReconciled && (joint || x.spouse.isEmpty) &&
    !(x.first.isEmpty && x.spouse.isEmpty) &&
    x.otherFederal.all (fun p => p.source != .wage3402 && p.withheld.year == 2025 && p.received.year == 2025))
  let first ← collectW2s x.first
  let second ← collectW2s x.spouse
  let both := first++second
  let sums := wagesReported both
  let pay := taxReported both
  let wages := Payroll.dollars sums.federalIncome
  let spouse := Payroll.dollars (wagesReported second).federalIncome
  let ca := Payroll.dollars (pay.stateIncome+x.otherStateWithholdingCents)
  let disability := Payroll.dollars pay.disability
  let bases := Wages.Earners.mk (contributionWages first) (contributionWages second)
  guard ((h.wages == 0 || h.wages == wages) && (h.wagesSpouse == 0 || h.wagesSpouse == spouse) &&
    i.wageBases.all (fun z => z.first == bases.first && z.spouse == bases.spouse))
  let jan : California.Date := ⟨2025,1,1⟩
  let other := if joint then some (salaryWorker second) else none
  let taxes := WithholdingLedger.mk [jan] jan (both.flatMap (·.wages31)++x.otherFederal)
    (some (salaryWorker first)) other true
  let (w,n) ← credit31Amounts taxes
  let medical := computedAdditionalCents both
  let withholding := w+n+Payroll.dollars medical
  let user := x.application.payments.getD (familyPayments 0 0)
  let sal := i.localTaxes?.getD noWageDeposits
  guard ((user.federal.withheld == 0 || user.federal.withheld == withholding) &&
    (user.california.withheld == 0 || user.california.withheld == ca) &&
    (sal.caWithholding == 0 || sal.caWithholding == ca) &&
    (sal.mandatoryDisability == 0 || sal.mandatoryDisability == disability))
  let deposits := {user with
    federal := {user.federal with withheld := withholding},california := {user.california with withheld := 0}}
  let income := {h with wages := wages,wagesSpouse := spouse}
  let state := i.base.california
  let difference := (Payroll.dollars sums.stateIncome:Int)-wages
  let adjustments := Personal.supportAdjustment state.adjustments difference
  let localTax := {sal with caWithholding := ca,mandatoryDisability := disability}
  let prepared := {i with
    base := {i.base with household := income,california := {state with adjustments}},
    localTaxes? := some localTax,wageBases := some bases}
  let next := {x.application with income := prepared,payments := some deposits}
  let expected := (both.map (fun z => personalMedicareWithholding z.wages.medicare)).sum
  return ⟨first,second,taxes,medical,expected,next⟩

structure WageHouseholdResults where
  wagesBothCents : PayrollCash
  withholdingCents : PayrollCash
  requiredCentsIfKnown : Option PayrollCash
  perEmployerFICA : List Nat
  expectedAdditionalMedicareCents : Nat
  additionalMedicareCreditCents : Nat
  additionalMedicareLiability : Nat
  excessSSCreditCents : Nat
  seekEmployerAdjustmentCents : Nat
  section31Dollars : Nat × Nat
  applied : HomeownerAccount
  deriving DecidableEq, Repr, ToJson

def datedWageLedger (m : MatchedPayroll) : Option WithholdingLedger :=
  if (m.first++m.spouse).all (·.expectedAll.isSome) then some m.tax31 else none

def filePayroll (x : WageHousehold) : Option WageHouseholdResults := do
  let matched ← matchedWageReturn x
  let issued := matched.first ++ matched.spouse
  let order ← credit31Amounts matched.tax31
  let r ← fileHomeCredits matched.returnFacts
  let input := matched.returnFacts.income
  let p ← (Personal.prepare input).toOption
  let medical := (p.events.selfEmployment?.map SE.Earnings.additionalMedicare).getD
    (Wages.extraMedicare input.base.household input.wageBases)
  let expected := (issued.mapM ReconciledW2.expectedAll).map (fun items => items.foldl combineCash {})
  let errors := wageRecoveryDue (salaryWorker matched.first)+wageRecoveryDue (salaryWorker matched.spouse)
  return ⟨wagesReported issued,taxReported issued,expected,issued.map (·.employerTaxCents),
    matched.expectedCumulativeMedical,matched.line25cMedical,medical.toNat,
    payrollExcessPosted matched.tax31,errors,order,r⟩

def payrollHouseholdRule (key : String) (x : WageHousehold) : Option (Resolution WageHouseholdResults) := do
  guard (["US:3101","US:3102","US:3111","US:3402","US:6051"].contains key)
  let r ← filePayroll x
  return .onlyWhen true r r

theorem payrollHousehold_exact (k : String) (x : WageHousehold) (v : WageHouseholdResults) :
    resolve (payrollHouseholdRule k) x = some v ↔ permits (payrollHouseholdRule k) x v :=
  prescribed_effect _ _ _

def annualWorker (joint : Bool) (jobs : List WageJob) : WageHousehold :=
  let h : TaxCode.Individual.Household :=
    {filing := if joint then .mfj else .single,head := ⟨35,false⟩,
     spouse := if joint then some ⟨35,false⟩ else none}
  let sal := {noWageDeposits with domesticRealOther := 14000}
  let x : Personal.Input := {base := {Cases.baseline.base with household := h},localTaxes? := some sal}
  {application := {income := x,certificate := none,allOtherItemsAndOverlapChecked := true},
   first := jobs,taxableIncomeAndOtherClaimsReconciled := true}

def changingEmployers (overheld : Nat) :=
  annualWorker false [physicalW2 1 120000 17000 8500 overheld,physicalW2 2 120000 17000 8500 0]

def marriedAbove200 := annualWorker true [physicalW2 1 240000 34000 17000 0]

def monthlyPartial (voluntary : Nat) : WageHousehold :=
  let q := annualWorker false [partialYearJob voluntary]
  let i := q.application.income
  let t := {i with localTaxes? := some noWageDeposits}
  {q with application := {q.application with income := t}}

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

theorem individual_trigger_and_joint_liability :
    (filePayroll marriedAbove200).map
      (fun v => (v.additionalMedicareCreditCents,v.additionalMedicareLiability)) = some (36000,0) ∧
    (filePayroll (changingEmployers 25000)).map (fun v =>
      (v.additionalMedicareCreditCents,v.additionalMedicareLiability,v.excessSSCreditCents,
       v.seekEmployerAdjustmentCents,v.section31Dollars.1)) = some (0,360,396180,25000,37962) ∧
    (filePayroll (changingEmployers 0)).map (·.applied.taxes.combinedNetTax) =
      (Payroll.jointReturn (Payroll.dualWage false false)).toOption.map (·.owner.netTax) :=
  by decide +kernel

theorem actual_election_increases_federal_refund :
    let net := fun d => (filePayroll (monthlyPartial d)).bind (·.applied.taxes.balanceDueLessRefund)
    (net 0).isSome ∧ net 5000 = (net 0).map (fun p => (p.1-50,p.2)) :=
  by decide +kernel

def correctedPartYear : WageHousehold :=
  let q := monthlyPartial 5000
  let day := firstTermPayday 5000
  let issued := ((paycheck {} day).map (·.employeeWithheld)).getD {}
  let actual := {issued with federalIncome := 6000}
  let job : WageJob := ⟨1,.privateFirm,.paydays false 0 [{day with actual := some actual}],true⟩
  {q with first := [job]}

theorem actual_wages_and_dates :
    (filePayroll correctedPartYear).map (fun r =>
      (r.requiredCentsIfKnown.map (·.federalIncome),r.section31Dollars.1)) = some (some 5000,60) ∧
    ((matchedWageReturn correctedPartYear).bind datedWageLedger).isSome ∧
    ((matchedWageReturn marriedAbove200).bind datedWageLedger).isNone :=
    by decide +kernel

end TaxLaw.BusinessCreditsLaw
