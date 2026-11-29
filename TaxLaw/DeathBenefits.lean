import TaxLaw.EmployerPolicy

namespace TaxLaw.Proceeds
open SourceReading Lean

structure SafetyOfficer where
  died : Date
  yearPaid : Nat
  lineOfDuty : Bool
  plan401aGovernment : Bool
  currentFormerSpouseOrChild : Bool
  intentionalMisconductOrIntendedDeath : Bool
  voluntaryIntoxication : Bool
  grossNegligence : Bool
  payeeContributedSubstantially : Bool
  survivorAnnuity : Nat
  portionFromOfficerService : Nat

def official (ca : Bool) (x : SafetyOfficer) :=
  x.died.valid && x.died.year ≤ x.yearPaid && x.yearPaid ≥ 1997 &&
    (x.died.year > 1996 || (!ca && x.yearPaid > 2001)) &&
  x.lineOfDuty && x.plan401aGovernment && x.currentFormerSpouseOrChild &&
  !x.intentionalMisconductOrIntendedDeath && !x.voluntaryIntoxication && !x.grossNegligence &&
  !x.payeeContributedSubstantially

theorem service_dates (x : SafetyOfficer) (d : x.died.year ≤ 1996) :
    official true x = false := by simp [official,Nat.not_lt.mpr d]

structure Accelerated where
  policyBenefitOrQualifiedViatical : Bool
  businessInterestOfOtherTaxpayer : Bool
  monthsAfterPhysicianCertification : Option Nat
  chronicallyIll : Bool
  qualifiedContractAndCareStandards : Bool
  unreimbursedExpenseOrRemaining7702BdLimit : Nat
  amount : Nat

def acceleration (x : Accelerated) :=
  if !x.policyBenefitOrQualifiedViatical || x.businessInterestOfOtherTaxpayer then 0
  else if x.monthsAfterPhysicianCertification.any (· ≤ 24) then x.amount
  else if x.chronicallyIll && x.qualifiedContractAndCareStandards then
    min x.amount x.unreimbursedExpenseOrRemaining7702BdLimit
  else 0

inductive Payment where
  | insurance (p : Death)
  | preDeath (v : Accelerated)
  | installments (proratedExempt actual : Nat)
  | officer (p : SafetyOfficer)
  | employee (specified692d4 astronautOnDutyAfter2002 : Bool)
      (employerBenefits payableRegardless noncontingentIncidental401a501a : Nat)

inductive Effect where
  | insurance (p : Amount)
  | asDeathBenefitSubjectToOtherLimits (value : Nat)
  | excluded (value : Nat)

def relevant (ca : Bool) : Payment → Bool
  | .insurance p => complete p
  | .preDeath _ => true
  | .installments e v => e ≤ v
  | .officer p => official ca p && p.portionFromOfficerService ≤ p.survivorAnnuity
  | .employee t a v normal exempt => (t || a) && exempt ≤ normal && normal ≤ v

def treatment (ca : Bool) : Payment → Effect
  | .insurance p => .insurance (proceeds (if ca then .individualCA else .federal) p)
  | .preDeath v => .asDeathBenefitSubjectToOtherLimits (acceleration v)
  | .installments e _ => .excluded e
  | .officer p => .excluded p.portionFromOfficerService
  | .employee _ _ v normal exempt => .excluded (v-normal+exempt)

def individual : Article "US:101" := ⟨direct (relevant false) (treatment false)⟩
def state : Article "CA:17132.5" := ⟨direct (relevant true) (treatment true)⟩

structure Comparison where
  federal : Amount
  corporateCalifornia : Amount
  deriving DecidableEq, Repr, ToJson

def comparison (x : Death) : Except String Comparison := do
  if !complete x || x.died.year != 2025 then
    throw "Verify lump-sum life proceeds, legally effective issue date, payments, transfer limits and lifetime tests"
  return ⟨proceeds .federal x,proceeds .corporateCA x⟩

def employer (day : Nat) (consent := false) : Death :=
  ⟨true,⟨2025,11,1⟩,500000,3000,⟨false,.unrelated,false,false,0⟩,
     ⟨true,true,⟨2010,1,day⟩,true,consent,true,true,false,false,0,80000⟩,false,false,[],false⟩

theorem january :
    let v := fun day c => (comparison (employer day c)).toOption.map
      (fun y => (y.federal.excluded,y.corporateCalifornia.excluded))
    v 1 false = some (80000,500000) ∧ v 2 false = some (80000,80000) ∧
      v 2 true = some (500000,500000) := by decide +kernel

end TaxLaw.Proceeds
