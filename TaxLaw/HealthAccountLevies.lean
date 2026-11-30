import TaxLaw.MarketEntries
import TaxLaw.ComparableAccounts

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive ContractFault where
  | applications | reporting | marketingFiling | salesStandards | misrepresentation
  | recommendation | outlineFormat | shoppersGuide | rightToReturn | outline
  | certificates | summary | monthlyReport | incontestability
  | delivery (elapsedSinceApproval : Nat)
  | explanation (daysAfterWrittenRequest : Nat) | denialData (daysAfterWrittenRequest : Nat)
  | qualifiedDisclosure
  deriving Repr, BEq, ToJson, FromJson

def contractFaultRow : ContractFault → Nat × Bool
  | .applications => (5,true) | .reporting => (6,true) | .marketingFiling => (7,true)
  | .salesStandards => (8,true) | .misrepresentation => (9,true)
  | .recommendation => (11,true) | .outlineFormat => (12,true) | .shoppersGuide => (13,true)
  | .rightToReturn => (15,true) | .outline => (16,true)
  | .certificates => (17,true) | .summary => (18,true)
  | .monthlyReport => (19,true) | .incontestability => (20,true)
  | .delivery n => (22,n > 30)
  | .explanation n => (24,n > 60) | .denialData n => (25,n > 60)
  | .qualifiedDisclosure => (26,true)

-- Anonymous ordinal keys identify a contract, insured and day.
structure DutyOmission where
  key : Nat × Nat × Nat
  missing : ContractFault
  qualifiedContract : Bool
  satisfiedStricterStateRule : Bool
  deriving Repr, ToJson, FromJson

structure LongCareFaults where
  missing : List DutyOmission
  grantedWaiver : Nat
  deriving Repr, ToJson, FromJson

def chargeableCare (x : LongCareFaults) :=
  x.missing.filter (fun a => a.qualifiedContract && !a.satisfiedStricterStateRule &&
    (contractFaultRow a.missing).2)
def longCareCharge (x : LongCareFaults) :=
  EmployeePlan.policyPenalty ((chargeableCare x).map DutyOmission.key) x.grantedWaiver

def insuranceFaultsRows (x : LongCareFaults) : TradeRows :=
  let yrs := chargeableCare x
  let count (lo hi : Nat) := ((yrs.filter (fun a =>
    let i := (contractFaultRow a.missing).1
    lo ≤ i && i ≤ hi)).map DutyOmission.key).eraseDups.length
  let failAt (i : Nat) := countIf (count i i > 0) (count i i)

  [[valueIf true (longCareCharge x)],
   [valueIf true (EmployeePlan.policyPenalty (yrs.map DutyOmission.key) 0)],
   [valueIf true x.grantedWaiver],
   [countIf true (count 5 25)],
   [countIf true (count 5 13)],
   [failAt 5],
   [failAt 6],
   [failAt 7],
   [countIf true (count 8 9)],
   [failAt 9],
   [traceIf true "No mandatory question under excluded model provisions"],
   [failAt 11],
   [failAt 12],
   [failAt 13],
   [countIf true (count 15 20)],
   [failAt 15],
   [failAt 16],
   [failAt 17],
   [failAt 18],
   [failAt 19],
   [failAt 20],
   [checkIf (!yrs.isEmpty) "Use section 7702B(g) model texts"],
   [failAt 22],
   [countIf true (count 24 25)],
   [failAt 24],
   [failAt 25],
   [failAt 26],
   [countIf true (count 5 26)],
   [countIf true (x.missing.filter DutyOmission.satisfiedStricterStateRule).length]]


def groupsOnMethod (x : EmployeePlan.EmployerAccount) (percent : Bool) :=
  [true,false].flatMap fun family => [true,false].filterMap fun part =>
    let ps := x.comparableEmployees.filter (fun p => EmployeePlan.category p == (family,part))
    if !ps.isEmpty && ps.all (fun a => ps.all (EmployeePlan.pairwise x.hsaNotArcher percent a))
    then some (family,part) else none

def msaParityRows (x : EmployeePlan.EmployerAccount) : TradeRows :=
  let q := !x.hsaNotArcher && (EmployeePlan.compare x).isOk
  let gross := EmployeePlan.noncomparableCents x
  let people := x.comparableEmployees
  let stat (f : EmployeePlan.Participant → Bool) := countIf q (people.filter f).length

  [[ratioIf q (gross-x.grantedWaiverCents : Nat) 100, checkIf (!q) "Verify comparable Archer MSA employees"],
   [ratioIf q gross 100],
   [ratioIf q x.grantedWaiverCents 100],
   [valueIf (q && EmployeePlan.comparable x) 0],
   [valueIf (q && EmployeePlan.comparable x) 0],
   [countIf q (groupsOnMethod x false).length],
   [countIf q (groupsOnMethod x true).length],
   [stat (fun p => p.monthsEligible < 12)],
   [countIf q people.length],
   [countIf q people.length],
   [stat EmployeePlan.Participant.familyPlan],
   [stat EmployeePlan.Participant.familyPlan],
   [stat (fun p => p.usualHours < 30)],
   [stat (fun p => p.usualHours < 30)],
   [valueIf q x.aggregateContributions],
   [checkIf q "Section 220 eligible classes"]]


def hsaParityRows (x : EmployeePlan.EmployerAccount) : TradeRows :=
  let q := x.hsaNotArcher && (EmployeePlan.compare x).isOk
  let gross := EmployeePlan.noncomparableCents x

  [[ratioIf q (gross-x.grantedWaiverCents : Nat) 100, checkIf (!q) "Verify comparable HSA employees"],
   [ratioIf q gross 100],
   [checkIf q "Special regulatory groups and methods"],
   [traceIf (q && EmployeePlan.comparable x && !EmployeePlan.comparable {x with hsaNotArcher := false}) "Preferred lower-paid contributions"]]

structure HealthAccountTaxes where
  care : LongCareFaults
  employers : List EmployeePlan.EmployerAccount
  deriving Repr, ToJson, FromJson

def groupHealthTaxes (x : HealthAccountTaxes) : Option Nat := do
  let parity ← x.employers.mapM (fun e => (EmployeePlan.compare e).toOption)
  return 100*longCareCharge x.care+(parity.map EmployeePlan.AccountsTax.afterActualWaiverCents).sum

def failedDenial : LongCareFaults :=
  ⟨[⟨(1,1,100),.denialData 61,true,false⟩,⟨(1,1,100),.explanation 61,true,false⟩,
    ⟨(2,1,100),.delivery 30,true,false⟩,⟨(1,2,100),.outline,true,true⟩],0⟩
def pairedAccounts : HealthAccountTaxes :=
  ⟨failedDenial,[EmployeePlan.accountsCompare false 30,EmployeePlan.accountsCompare true 30]⟩
theorem no_double_insured_day :
    longCareCharge failedDenial = 100 ∧ groupHealthTaxes pairedAccounts = some 87000 := by decide +kernel

def healthAccountLeviesCalcRule (k : String) (x : HealthAccountTaxes) : Option (Resolution Nat) := do
  guard (["US:4980C","US:4980E","US:4980G"].contains k)
  let r ← groupHealthTaxes x
  return .onlyWhen true r r

theorem healthAccountLeviesCalc_exact (k : String) (x : HealthAccountTaxes) (r : Nat) :
    resolve (healthAccountLeviesCalcRule k) x = some r ↔ permits (healthAccountLeviesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive HealthAccountIssue where
  | insuranceFaults (facts : LongCareFaults)
  | msaParity (facts : EmployeePlan.EmployerAccount)
  | hsaParity (facts : EmployeePlan.EmployerAccount)
  deriving Repr, ToJson, FromJson

def healthAccountLeviesPlan : HealthAccountIssue → Plan TradeEffect
  | .insuranceFaults x => ⟨"US:4980C",insuranceFaultsRows x⟩
  | .msaParity x => ⟨"US:4980E",msaParityRows x⟩
  | .hsaParity x => ⟨"US:4980G",hsaParityRows x⟩

abbrev healthAccountLeviesRule := readPlan healthAccountLeviesPlan
theorem healthAccountLevies_cases (k : String) (x : HealthAccountIssue) (v : Judgments TradeEffect) :
    resolve (healthAccountLeviesRule k) x = some v ↔ permits (healthAccountLeviesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
