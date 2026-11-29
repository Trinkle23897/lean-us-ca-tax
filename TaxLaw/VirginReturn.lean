import TaxLaw.IslandResidence
import TaxLaw.RevisedStateCredit
namespace TaxLaw.International
open Lean SourceReading

-- Determine the governing spouse without applying community
-- property. A tie with different statuses calls for review.
def viSpouse (i j : Int) (a b : Bool) : Option Bool :=
  if i > j || a == b then some a else if j > i then some b else none
structure ToUSVI where
  totalTax : Nat
  notToBeAllocated32 : Nat
  worldwideAGI : Nat
  viAGI : Nat
  paidOrToBePaid : Nat
  deriving Repr, ToJson, FromJson
structure DistributionVI where
  viTax36 : Nat
  credited : Nat
  overpaymentVI : Nat
  stillDueVI : Nat
  netUSAfterVI : Nat
  deriving DecidableEq, Repr, ToJson
def payVI (q : ToUSVI) : DistributionVI :=
  let portion := weight (q.totalTax-q.notToBeAllocated32) ⟨q.viAGI,q.worldwideAGI⟩
  let c := min q.paidOrToBePaid portion
  ⟨portion,c,q.paidOrToBePaid-c,portion-c,q.totalTax-c⟩
theorem no_second_tax (x : ToUSVI) :
    let t := payVI x
    t.netUSAfterVI+t.credited = x.totalTax ∧ t.stillDueVI+t.credited = t.viTax36 ∧
    (t.stillDueVI = 0 → t.netUSAfterVI+t.viTax36 = x.totalTax) := by
  simp only [payVI,weight]; omega

inductive VI where
  | bothCountries (allocation : ToUSVI)
  | resident (reportsWorldIdentifiesSourcesFullyPays : Bool) (allReportedGross : Nat)
def usVI : Article "US:932" :=
  ⟨direct (fun q : VI => match q with
       | .resident .. => true
       | .bothCountries v => v.worldwideAGI > 0)
     (fun q => match q with
       | .resident ok n => Sum.inl (if ok then n else 0)
       | .bothCountries v => Sum.inr (payVI v))⟩
structure ReductionVI where
  allocated932b : Bool
  viSourceOrConnectedTax : Nat
  additionalForeignNonConnectedTax : Nat
  foreignCorp : Bool
  usVote : Markets.Fraction
  usValue : Markets.Fraction
def scope934 (q : ReductionVI) :=
  let small := fun v : Markets.Fraction => v.valid && v.owned*10 < v.total
  let foreign := q.foreignCorp && small q.usVote && small q.usValue
  if q.allocated932b then 0 else
    q.viSourceOrConnectedTax+(if foreign then q.additionalForeignNonConnectedTax else 0)
def territoryMayReduce : Article "US:934" :=
  ⟨direct (fun _ => true) scope934⟩

structure VisitorVI where
  usCitizenFullYearStateResidentNotIslandResident : Bool
  serviceSalaryContinentalUS : Nat
  serviceSalaryIslands : Nat
  viPaidActual : Nat
  -- None means a genuine open question. Never assume the federal
  -- allocation satisfies California's "imposed by and paid to".
  independentlyQualifiedScheduleSPayment : Option Nat
  solelyWagesAndStandardDeductionsNoOtherCredits : Bool
  deriving Repr, ToJson, FromJson
structure AllocatedVI where
  annualBeforeSplit : Personal.Output
  ledger : DistributionVI
  usUponFullPayment : Nat
  allowedScheduleS : Option Nat
  usVIAndStateAfterConfirmedPayment : Option Int
  deriving Repr, ToJson
def visitorVI (v : VisitorVI) : Except String AllocatedVI := do
  let pay := v.serviceSalaryContinentalUS+v.serviceSalaryIslands
  if !v.usCitizenFullYearStateResidentNotIslandResident ||
     !v.solelyWagesAndStandardDeductionsNoOtherCredits || pay < 40000 || pay > 180000 ||
     v.serviceSalaryIslands == 0 then
    throw "Only age-35 full-year US citizen and California resident, not USVI resident, ordinary wages with verified sourcing and no other payments, allocations, excluded taxes or credits."
  let h : TaxCode.Individual.Household := {filing := .single,head := {age := 35},wages := pay}
  let person : Personal.Input := {base := ⟨2025,[],h,{residence := .resident,items := {propertyPaid := 0}},some false,some false⟩}
  let x ← Personal.calculate person
  let u := x.federal.line.netTax.toNat
  let l := payVI ⟨u,0,pay,v.serviceSalaryIslands,v.viPaidActual⟩
  let some allowed := v.independentlyQualifiedScheduleSPayment
     | return ⟨x,l,u-l.viTax36,none,none⟩
  if allowed > l.credited then throw "Net income tax actually paid to and imposed by VI must be separately established."
  let place : Reciprocal.StateFacts := ⟨"VI",false,true,false,false,false,false,false,false,false⟩
  let tax : Reciprocal.Payment := ⟨.individual,.netIncome,allowed,1,1⟩
  let i := v.serviceSalaryIslands
  let assessment ← Reciprocal.allowance ⟨person,⟨place,tax,i,i,i⟩,true,none⟩
  return ⟨x,l,u-l.viTax36,some assessment.initialCredit,some (x.netTax-assessment.initialCredit)⟩
def workingVI (paid : Nat) (verified : Option Nat := none) : VisitorVI :=
  ⟨true,90000,30000,paid,verified,true⟩
end TaxLaw.International
