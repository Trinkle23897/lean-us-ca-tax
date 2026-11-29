import TaxLaw.MedicalReturn

namespace TaxLaw.Medical
open SourceReading Lean TaxCode.Individual

inductive Item where
  | treatmentOrInsurance
  | transport
  | drug (prescribedOrInsulin : Bool)
  | cosmetic (necessitatedByStatutoryDeformity : Bool)
  | care7702B (relative : Bool) (licensedProfessional : Bool) (relatedCompany : Bool)
  | hotel (necessaryNotLavishNoSignificantRecreationHospitalCare : Bool) (eligiblePersonNights : Nat)
  | longTermPolicy7702B
  | other
  deriving Repr, FromJson, ToJson

def insuranceLimit (yearEndAge : Nat) :=
  if yearEndAge ≤ 40 then 480 else if yearEndAge ≤ 50 then 900 else
  if yearEndAge ≤ 60 then 1800 else if yearEndAge ≤ 70 then 4810 else 6020

def mileageCents (miles tollsAndParking : Nat) := 21*miles + tollsAndParking

structure Expense where
  kind : Item
  paid : Nat
  compensatedOrPreTax : Nat
  assignedCredit21OrDeductedElsewhere : Nat
  deriving Repr, ToJson, FromJson

def balance (e : Expense) := e.paid-e.compensatedOrPreTax-e.assignedCredit21OrDeductedElsewhere

/-- Lodging grouped only at a common rate for each person-night,
    so cheaper nights cannot offset a night above the limit. -/
def regular (e : Expense) :=
  let a := balance e
  match e.kind with
  | .treatmentOrInsurance | .transport => a
  | .drug b | .cosmetic b => if b then a else 0
  | .care7702B r l c => if (r && !l) || c then 0 else a
  | .hotel b n => if b then min (50*n) a else 0
  | _ => 0

def premium (e : Expense) := match e.kind with
  | .longTermPolicy7702B => balance e
  | _ => 0

structure Patient where
  anonymousKey : Nat
  eligiblePerson : Bool
  age : Nat
  priorLTCUsedUnder162l : Nat
  bills : List Expense
  deriving Repr, ToJson, FromJson

def careLimit (p : Patient) :=
  min (p.bills.map premium).sum (insuranceLimit p.age - p.priorLTCUsedUnder162l)
def costs (p : Patient) :=
  if p.eligiblePerson then (p.bills.map regular).sum + careLimit p else 0
def good (xs : List Patient) :=
  (xs.map Patient.anonymousKey).eraseDups.length == xs.length && xs.all (fun p =>
    p.priorLTCUsedUnder162l ≤ insuranceLimit p.age &&
    p.bills.all (fun e => e.compensatedOrPreTax + e.assignedCredit21OrDeductedElsewhere ≤ e.paid))
def aboveFloor (usd : Nat) (agi : Int) := usd - ((agi.toNat*75+500)/1000)

theorem per_insured (p : Patient) (h : p.priorLTCUsedUnder162l ≤ insuranceLimit p.age) :
    careLimit p+p.priorLTCUsedUnder162l ≤ insuranceLimit p.age := by unfold careLimit; omega

theorem car_example : mileageCents 2800 10000 = 68800 := by decide +kernel

inductive Treatment
  | patientYear (xs : List Patient) (agi : Int)
  | estate (whenIncurred paid death : Date) (eligibleEstate2053 waiverAndStatement : Bool)

def recognize : Treatment → Bool
  | .patientYear xs _ => good xs
  | .estate a b d eligible consent =>
    a.valid && b.valid && d.valid && a.stamp ≤ d.stamp && d.stamp < b.stamp &&
    b.stamp ≤ (ISO.afterMonths d 12).stamp && (!eligible || consent)

inductive Finding
  | deduct (usd : Nat)
  | treatAsPaid (date : Date)
def decideCare : Treatment → Finding
  | .patientYear xs agi => .deduct (aboveFloor (xs.map costs).sum agi)
  | .estate a .. => .treatAsPaid a

def service : Article "US:213" := ⟨direct recognize decideCare⟩
def oldFloor : Article "CA:17241" :=
  ⟨direct (fun x : Nat × Nat × Int => x.1 < 2021) (fun x => aboveFloor x.2.1 x.2.2)⟩

structure Itemized where
  person : Personal.Input
  patients : List Patient
  paidInYearAndIdenticalNetAmountsIncludingHSAAndLodgingVerified : Bool
  deriving Repr, ToJson, FromJson

structure Costs where
  byPerson : List Nat
  overFloor : Nat
  owner : Personal.Output
  deriving Repr, ToJson

def medical (x : Itemized) : Except String Costs := do
  let r := x.person
  let h := r.base.household
  if !good x.patients || !x.paidInYearAndIdenticalNetAmountsIncludingHSAAndLodgingVerified ||
      h.medicalExpenses != 0 || r.base.california.items.medicalDifference != 0 ||
      r.hsa.isSome || !pristine r then throw "Review patient, annual limits, prior benefits and state adjustments"
  let bills := x.patients.map costs
  let y ← Personal.calculate {r with base := {r.base with household := {h with medicalExpenses := bills.sum}}}
  if y.federal.line.agi < 0 then throw "Negative AGI requires a separately reviewed Schedule A"
  return ⟨bills,aboveFloor bills.sum y.federal.line.agi,y⟩

def parent (age : Nat) : Itemized :=
  let p : Patient := ⟨1,true,age,0,
    [⟨.treatmentOrInsurance,30000,7000,0⟩,⟨.longTermPolicy7702B,7500,0,0⟩,
      ⟨.hotel true 3,360,0,0⟩,⟨.cosmetic false,900,0,0⟩]⟩
  ⟨Cases.baseline,[p],true⟩

end TaxLaw.Medical
