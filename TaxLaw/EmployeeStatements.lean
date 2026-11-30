import TaxLaw.EmployerGroupTerm
import TaxLaw.PayrollStatements
import TaxLaw.EmployerRecords

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
deriving instance Repr, ToJson, FromJson for Payroll.W2Status

inductive HealthCoveragePortion where
  | group106 | civilianGovernment | medicalAccount | salaryReductionFSA
  | excepted9832orLongCare | standaloneOralOrVision | taxableSupplementNo162l | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure HealthCoverageCost where
  kind : HealthCoveragePortion
  employeeCents : Nat
  employerCents : Nat
  regulatoryRelief : Bool := false
  deriving Repr, ToJson, FromJson

def HealthCoverageCost.reportable (p : HealthCoverageCost) :=
  !p.regulatoryRelief && (p.kind == .group106 || p.kind == .civilianGovernment)

structure RailStatement where
  requestedAndAlsoMedicalWages : Bool
  compensationCents : Nat
  deductedCents : Nat
  hospitalCents : Nat
  deriving Repr, ToJson, FromJson

structure SickStatement where
  qualifiedNonwageThirdPartyPay : Bool
  grossCents : Nat
  excluded104Cents : Nat
  withheld3402oCents : Nat
  receivedByEmployer : Bool
  deriving Repr, ToJson, FromJson

/-- Amounts from independently classified W-2 payroll. The §3401(a)
    wage amount excludes nonwithholding items that appear in box 1.
    Benefits are annual amounts and are already in payroll where
    taxable. Health expenses are valued under the COBRA rules. -/
structure StatementEmployer where
  facts : Payroll.W2Status
  evidence : Option WageJob
  finalPayDate : Date
  ordinary3401Cents : Nat
  electiveIncluding457 : Nat := 0
  designatedRoth : Nat := 0
  dependentCare : Nat := 0
  armedForcesEarned : Option Nat := none
  mSA : Nat := 0
  hSA : Nat := 0
  deferred409A : Nat := 0
  permittedQSEHRA : Nat := 0
  included83i : Nat := 0
  outstanding83i : Nat := 0
  health : List HealthCoverageCost := []
  priorYearW2s : Nat := 0
  reportOptionalHealth : Bool := false
  cashTipsReported : Nat := 0
  qualifiedOvertime : Nat := 0
  namedTipOccupation : Bool := false
  peaceCorpsOrUniformedService : Bool := false
  railroad : Option RailStatement := none
  sick : Option SickStatement := none
  closed : List Date := []
  circumstancesAndAllWageAmountsVerified : Bool
  deriving Repr, ToJson, FromJson

structure EmployeeStatementDuties where
  ordinaryStatement : Bool
  ordinaryStatute : Date
  ordinaryInstructions : Date
  customaryJanuary : Date
  thirdPartyDate : Date
  sponsoredHealth : Option Nat
  relief6721and6722 : Bool
  wages : PayrollCash
  withheld : PayrollCash
  deriving Repr, DecidableEq, ToJson

def requestedStatement (request : Option Date) (closed : List Date) : Option Date :=
  let ordinary := Date.mk 2026 1 31
  let raw := (request.map (California.Statute.plusDays 30)).getD ordinary
  Returns.following (if raw.stamp < ordinary.stamp then raw else ordinary) closed

def wageStatementDuties (x : StatementEmployer) : Option EmployeeStatementDuties := do
  let s := x.facts
  let request := s.terminatedEarlyRequested
  let last := x.finalPayDate
  guard (x.circumstancesAndAllWageAmountsVerified && last.valid && last.year == 2025 &&
    request.all (fun d => d.valid && (d.year == 2025 || d.year == 2026)) &&
    x.closed.all (·.valid) && x.designatedRoth ≤ x.electiveIncluding457 &&
    x.railroad.all (fun r => r.hospitalCents ≤ r.deductedCents) &&
    x.sick.all (fun q => q.excluded104Cents+q.withheld3402oCents ≤ q.grossCents))
  let evidence ← x.evidence.mapM reportedOrComputed
  let w := (evidence.map (·.wages)).getD {}
  let paid := (evidence.map (·.withheld)).getD {}
  let payrollTax : Bool := paid.federalIncome+paid.medicare+paid.social > 0
  let armed := x.armedForcesEarned.isSome
  let duty := if armed then payrollTax || w.federalIncome>0 || w.medicare>0
    else Payroll.oweStatement s || payrollTax
  guard ((!duty || evidence.isSome) && x.cashTipsReported ≤ w.federalIncome && x.ordinary3401Cents ≤ w.federalIncome)
  let customary ← requestedStatement none x.closed
  let statute ← requestedStatement request x.closed
  let due ← requestedStatement (request.map (fun d => if d.stamp < last.stamp then last else d)) x.closed
  let sickDue ← Returns.following (Date.mk 2026 1 15) x.closed
  let health := x.health.filter HealthCoverageCost.reportable
  let applicable : Bool := duty && !health.isEmpty && (x.priorYearW2s ≥ 250 || x.reportOptionalHealth)
  let total := (health.map (fun p => p.employeeCents+p.employerCents)).sum
  return ⟨duty,statute,due,customary,sickDue,if applicable then some total else none,
    duty && Payroll.n62 2025 s,w,paid⟩

def individualStatementRows (x : StatementEmployer) : CreditRows :=
  let duties := wageStatementDuties x
  let d := Date.mk 2026 1 31
  let info := duties.getD ⟨false,d,d,d,d,none,false,{},{}⟩
  let p := info.withheld
  let w := info.wages
  let ok := info.ordinaryStatement
  let armed := ok && x.armedForcesEarned.isSome
  let h := fun k => ok && x.health.any (fun v => v.kind == k)
  let r := x.railroad.getD ⟨false,0,0,0⟩
  let rail := duties.isSome && x.railroad.isSome
  let requested := rail && r.requestedAndAlsoMedicalWages
  let sick := x.sick.getD ⟨false,0,0,0,false⟩
  let third := duties.isSome && sick.qualifiedNonwageThirdPartyPay && sick.grossCents>0
  let employer := third && sick.receivedByEmployer
  [[clause ok False (.date info.ordinaryStatute),
    requireReview duties.isNone "Check withholding duties, final payment, benefit amounts and holidays"],
   [note ok "Identify employer"],
   [note ok "Identify worker",note (ok && w.medicare>0) "Include identifying number"],
   [payInCents (ok && !armed) x.ordinary3401Cents],[payInCents ok p.federalIncome],
   [payInCents ok w.social,payInCents ok w.medicare],[payInCents ok (p.medicare+p.social)],
   [note true "Repealed in 2010"],
   [payInCents ok x.electiveIncluding457,payInCents ok x.designatedRoth],
   [payInCents ok x.dependentCare],[payInCents armed (x.armedForcesEarned.getD 0)],
   [payInCents ok x.mSA],[payInCents ok x.hSA],[payInCents ok x.deferred409A],
   [payInCents info.sponsoredHealth.isSome (info.sponsoredHealth.getD 0),
    note (ok && x.priorYearW2s < 250) "Prior-year small filer transition relief"],
   [note (h .medicalAccount) "Separate MSA and HSA from DD"],
   [note (h .salaryReductionFSA) "Exclude FSA salary reduction from DD"],
   [payInCents ok x.permittedQSEHRA],[payInCents ok x.included83i],[payInCents ok x.outstanding83i],
   [payInCents ok x.cashTipsReported,note (ok && x.namedTipOccupation) "Report covered tip occupation",
    note info.relief6721and6722 "2025 penalty relief for missing separate details with timely correct totals"],
   [payInCents ok x.qualifiedOvertime,note info.relief6721and6722 "2025 relief for separate overtime detail"],
   [note (armed || (ok && x.peaceCorpsOrUniformedService)) "Use §3121(i) special service base",
    note ok "Reported tips only; exclude social security agreement wages; apply authorized deferral minimum"],
   [payInCents armed w.federalIncome,note armed "Report all chapter 1 includible compensation"],
   [payInCents ok p.medicare,clause ok False (.date info.ordinaryInstructions),
    note ok "Early instructions also count from last payment when later"],
   [clause ok False (.date info.customaryJanuary),note ok "File required duplicate with SSA"],
   [note rail "Notify employee of Medicare credit or refund"],[note requested "Give employee railroad statement"],
   [payInCents requested r.compensationCents],[payInCents requested r.deductedCents],
   [payInCents requested r.hospitalCents],
   [clause third False (.date info.thirdPartyDate),note third "Furnish to employer"],
   [note third "Employee name",note (third && sick.withheld3402oCents>0) "Include SSN"],
   [payInCents third sick.grossCents],[payInCents third sick.withheld3402oCents],
   [note third "Third-party §3402(o)(2)(C) sick pay outside ordinary chapter 24 wages"],
   [note third "Substitutes for §6041 and subsection (a) on this payment"],
   [note third "Apply §6674 and §7204 to the required statement"],
   [clause employer False (.date info.customaryJanuary)],
   [note employer "Pass the payer's details to the employee"],
   [payInCents employer (sick.grossCents-sick.excluded104Cents),payInCents employer sick.excluded104Cents],
   [note (employer && ok) "Include with W-2 when practicable"],
   [note info.sponsoredHealth.isSome "Apply definition to code DD"],
   [note (h .group106) "Group coverage qualifying under §106"],
   [note (h .excepted9832orLongCare || h .standaloneOralOrVision || h .taxableSupplementNo162l)
     "Excluded coverage"],
   [note (h .excepted9832orLongCare) "Excepted benefits outside §9832(c)(1)(G) or long-term care"],
   [note (h .standaloneOralOrVision) "Separate mouth or eye policy"],
   [note (h .taxableSupplementNo162l) "Taxable supplement ineligible for §162(l)"],
   [note info.sponsoredHealth.isSome "Combine employer and employee payments"],
   [note (h .civilianGovernment) "Civilian government group plan"]]

def tippedW2 (complete : Bool) : StatementEmployer :=
  {facts := ⟨true,true,none,true,complete⟩,
   evidence := some (physicalW2 1 54000 2000 1000 0),ordinary3401Cents := 5400000,
   finalPayDate := ⟨2025,12,24⟩,priorYearW2s := 250,
   health := [⟨.group106,30000,420000,false⟩,⟨.salaryReductionFSA,30000,0,false⟩],
   cashTipsReported := 900000,qualifiedOvertime := 120000,
   circumstancesAndAllWageAmountsVerified := true}

def separatedW2 : StatementEmployer :=
  {tippedW2 true with
    facts := ⟨true,true,some ⟨2025,9,1⟩,false,true⟩,
    priorYearW2s := 249,finalPayDate := ⟨2025,9,10⟩}

set_option maxRecDepth 100000
theorem statement_dates_and_coverage :
    (wageStatementDuties (tippedW2 true)).map (fun d =>
      (d.ordinaryStatute.stamp,d.sponsoredHealth,d.relief6721and6722)) = some (20260202,some 450000,true) ∧
    (wageStatementDuties (tippedW2 false)).map (·.relief6721and6722) = some false ∧
    (wageStatementDuties separatedW2).map (fun d =>
      (d.ordinaryStatute.stamp,d.ordinaryInstructions.stamp,d.sponsoredHealth)) = some (20251001,20251010,none) :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
