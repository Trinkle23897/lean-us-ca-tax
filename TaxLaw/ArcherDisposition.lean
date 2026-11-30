import TaxLaw.ArcherContractMonths
import TaxLaw.HousingAndEducationInterest

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

inductive SuccessorMSA where
  | holder | divorce | survivingSpouse | estate | otherPerson
  deriving Repr, BEq, ToJson, FromJson

structure ArcherRecord where
  account : MsaYear
  monthIndex : Nat := 0
  -- Eligible medical payments for this year. The paired flag indicates
  -- qualifying coverage for the patient in the month of the expense.
  expenses : List (HealthExpense × Bool) := []
  grossDistributedBeforeDeemed : Nat := 0
  returnedPrincipal : Nat := 0
  earnedOnReturn : Nat := 0
  excessAndEarningsByExtendedDue : Bool := false
  rolledToHsaOrArcher : Nat := 0
  daysToRedeposit : Nat := 0
  otherRolloverInYear : Bool := false
  taxableAfter65 : Nat := 0
  taxableAfterDeathOrDisability : Nat := 0
  successor : SuccessorMSA := .holder
  fairValueAtDeath : Nat := 0
  decedentMedicalPaidWithinYear : Nat := 0
  item691c : Nat := 0
  deriving Repr, ToJson, FromJson

namespace ArcherRecord
def periodAllowed (x : ArcherRecord) (p : HealthExpense × Bool) :=
  p.2 || x.account.ordinaryCashByDeadline+x.account.excludedEmployer==0 ||
    p.1.kind== .federallyRequiredContinuation || p.1.kind== .whileReceivingUnemployment

def expense (x : ArcherRecord) (p : HealthExpense × Bool) :=
  if x.periodAllowed p then medicalBeforeDistribution {p.1 with atLeast65:=false} else 0

def excess (x : ArcherRecord) := x.account.ordinaryCashByDeadline-x.account.personal.getD 0
def returned (x : ArcherRecord) :=
  if x.excessAndEarningsByExtendedDue then min x.returnedPrincipal x.excess else 0
def earnings (x : ArcherRecord) :=
  if x.returned>0 then x.earnedOnReturn else 0
def rolled (x : ArcherRecord) :=
  if !x.otherRolloverInYear && x.daysToRedeposit≤60 then x.rolledToHsaOrArcher else 0

def expenseDistribution (x : ArcherRecord) :=
  x.grossDistributedBeforeDeemed-x.returned-x.earnings-x.rolled
def offset (x : ArcherRecord) := min x.expenseDistribution (x.expenses.map x.expense).sum
def portion (x : ArcherRecord) :=
  x.expenseDistribution+x.account.trust.deemedDistribution408e2Or4-x.offset

def balance (x : ArcherRecord) : Option Medical.Return := do
  let paid ← x.account.personal
  let noExtra := x.taxableAfter65+x.taxableAfterDeathOrDisability
  if noExtra>x.portion || x.returned+x.earnings+x.rolled>x.grossDistributedBeforeDeemed then none
  else
    let account : Medical.Archer :=
      ⟨x.account.census.admission,x.account.months,x.account.dependent,
       x.account.eligibleCompensation,paid,x.account.employer,
       x.expenseDistribution+x.account.trust.deemedDistribution408e2Or4,x.offset,noExtra⟩
    return Medical.assess account

def succession (x : ArcherRecord) :=
  match x.successor with
  | .estate => some x.fairValueAtDeath
  | .otherPerson => some (x.fairValueAtDeath-x.decedentMedicalPaidWithinYear)
  | _ => none

def lines (x : ArcherRecord) : List EstimateLine :=
  let q := x.account
  let a := q.trust
  let ok := qualifiedTrust a
  let v := x.balance
  let full := v.isSome
  let t := metTest
  let limit := 75*(MsaYear.bounds q.year true).2.1/100
  let offered := if a.validRollover223or220 then a.offered
    else if a.offeredInCash then min a.offered (limit-a.calendarDepositsBeforeOffer) else 0
  let byKind := fun k => baseLine ok
    ((x.expenses.filter (fun line => line.1.kind==k)).map x.expense).sum
  let r := full && x.returned>0
  let endAccount := x.succession.isSome
  let other := x.successor== .otherPerson
  let b := MsaYear.bounds q.year (q.family x.monthIndex)
  q.firstLines x.monthIndex ++
  [t ok,t ok,baseLine ok offered,t a.offeredInCash,fractionLine ok (3*(MsaYear.bounds q.year true).2.1) 4,
   t a.bankInsurerOrApprovedTrustee,t a.lifeInsuranceInvestmentForbidden,
   t a.comminglingOnlyInCommonTrustOrInvestmentFund,t a.nonforfeitable,
   baseLine ok (x.expenses.map x.expense).sum,taxLine ok "Exclude ordinary insurance.",
   t (x.expenses.any (fun e => [MedicalPayment.federallyRequiredContinuation,.qualifiedLongTermCare,
       .whileReceivingUnemployment].contains e.1.kind)),
   byKind .federallyRequiredContinuation,byKind .qualifiedLongTermCare,byKind .whileReceivingUnemployment,
   t (x.expenses.any fun e => !x.periodAllowed e),t ok,t ok,t a.validRollover223or220,
   baseLine ok q.ordinaryCashByDeadline,baseLine ok q.excludedEmployer,taxLine ok "Apply without community rules.",
   t a.custodialUnder408h,t ok ++ taxLine a.ubti511 "Tax under §511.",baseLine ok a.deemedDistribution408e2Or4,
   baseLine full x.offset,knownDollars (v.map (·.taxable)) ++
     missingEstimate (!full) "Reconcile account distributions and excepted amounts.",
   baseLine r x.returned,t r,t r,baseLine r x.earnings,baseLine full x.excess,
   knownDollars (v.map (·.addFederal)),baseLine full x.taxableAfterDeathOrDisability,baseLine full x.taxableAfter65,
   t (x.rolled>0),baseLine full x.rolled,t x.otherRolloverInYear,baseLine full x.offset,
   taxLine (x.successor== .divorce) "Nontaxable, spouse continues as holder.",
   taxLine (x.successor== .survivingSpouse) "Surviving spouse continues as holder.",
   t endAccount,taxLine endAccount "MSA ceases at death.",
   knownDollars x.succession ++ taxLine endAccount
     (if other then "Recipient in year of death." else "Last return of decedent."),
   baseLine other (min x.decedentMedicalPaidWithinYear x.fairValueAtDeath),baseLine other x.item691c,
   baseLine q.valid b.1,baseLine q.valid b.2.1,baseLine q.valid b.2.2,numbers q.valid 50,
   taxLine ok "File required trustee and holder reports."] ++ q.census.lines
end ArcherRecord

def archerMedical (year : Nat) : ArcherRecord :=
  {account:={year,trust:=ordinaryTrust,census:={selfEmployed:=true,participatingYear:=some 2007},
             maintainsEmployerCoverage:=false,eligibleCompensation:=40000,ordinaryCashByDeadline:=2000,
             months:=List.replicate 12 ⟨.individual,2850,4500,true,false⟩},
   grossDistributedBeforeDeemed:=2000,expenses:=[(⟨.care213d,true,true,true,false,400,0⟩,true)]}

set_option maxRecDepth 16000 in
theorem medical_savings_rates :
    (archerMedical 2025).balance=some ⟨1852,1600,320,200⟩ ∧
    (archerMedical 2026).account.personal=some 0 := by decide +kernel

set_option maxRecDepth 16000 in
theorem archer_reading_positions (x : ArcherRecord) : x.lines.length=157 := rfl

end TaxLaw.IncomeDeductionsLaw
