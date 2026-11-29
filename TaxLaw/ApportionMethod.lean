import TaxLaw.ApportionFactors

namespace TaxLaw.Multistate
open SourceReading Lean
open California.Enterprise (Factor singleSales)

inductive Method where | bySales | equalThree | doubleSales
  deriving DecidableEq, Repr, ToJson

/-- §25128(d), dollars of *gross* §25120 group business receipts.
    Remove group-internal transactions regardless of §25137 sales
    exclusions. The supporting activities are disjoint. -/
structure Revenue where
  agriculture : Nat
  extraction : Nat
  savingsOrFinancial : Nat
  other : Nat
  deriving Repr, ToJson, FromJson

def farmProcessing (onFarm unmanufactured : Bool) (operatorProduct total : Nat) :=
  onFarm && unmanufactured && 2*operatorProduct > total
def gross (r : Revenue) := r.agriculture+r.extraction+r.savingsOrFinancial+r.other
def qualified (r : Revenue) (year : Nat) :=
  r.agriculture+r.extraction+(if year < 2025 then r.savingsOrFinancial else 0)

def method (r : Revenue) (year : Nat) :=
  if 2*qualified r year > gross r then Method.equalThree
  else if 2013 ≤ year then .bySales else .doubleSales

def weighted : Article "CA:25128" :=
  ⟨direct (fun x : Revenue × Nat => gross x.1 > 0) (fun p => method p.1 p.2)⟩

theorem test2025 (s : Revenue) :
    method s 2025 = .equalThree ↔ s.agriculture+s.extraction > s.savingsOrFinancial+s.other := by
  simp [method,gross,qualified]; omega

/-- Do not divide until the last or total factors may disappear.
    Fractions for display are reduced to lowest terms. -/
def weightedBy (p l s : Factor) (salesWeight : Nat) : Factor :=
  ⟨p.here*l.total*s.total + l.here*p.total*s.total + salesWeight*s.here*p.total*l.total,
   (2+salesWeight)*p.total*l.total*s.total⟩

def denominator (r : Revenue) (year : Nat) (p l s : Factor) : Option Factor :=
  if !validShare s then none else
  let kind := method r year
  if kind = .bySales then some s else
  if !(validShare p && validShare l) then none else
    some (weightedBy p l s (if kind = .equalThree then 1 else 2))

def mandatorySales : Article "CA:25128.7" :=
  ⟨direct (fun x : Nat × Revenue × Int × Factor =>
      x.1 ≥ 2013 && method x.2.1 x.1 == .bySales && validShare x.2.2.2)
      (fun x => singleSales x.2.2.1 x.2.2.2)⟩

theorem no_payroll_needed (r : Revenue) (j : Nat) (rule : method r j = .bySales)
    (s : Factor) (h : validShare s = true) (payroll property : Factor) :
    denominator r j property payroll s = some s := by simp [denominator,rule,h]

inductive Substitute where | separateAccounts | removeFactors | additionalFactors | otherEquitable

def equitable : Article "CA:25137" :=
  ⟨direct (fun q : Bool × Bool × Substitute => q.1 && q.2.1)
    (fun q => (q.2.2,"Taxpayer may petition or Board may require for all or part"))⟩
def compact : Article "CA:25138" :=
  ⟨direct (fun provision : Nat => 25120 ≤ provision && provision ≤ 25137)
    (fun _ => "Uniform interpretation, no change inferred from reenactment by Compact Art. IV")⟩
def actName : Article "CA:25139" :=
  ⟨direct (fun provision : Nat => 25120 ≤ provision && provision ≤ 25139)
    (fun _ => "Uniform Division of Income for Tax Purposes Act")⟩
def accounts : Article "CA:25140" :=
  ⟨direct (fun commerciallyDomiciledHere : Bool => commerciallyDomiciledHere)
    (fun _ => "Separate accounting for dividend revenue, no inference in pending litigation")⟩

structure Firm where
  grossReceipts : Revenue
  netBusiness : Int
  federalAdjustment : Int
  stateAdjustment : Int
  regularSingleEntityHasNexusAndBothStates : Bool
  factorsSameForTestAndDivision : Bool
  activities : Corp.Activities
  financial : Bool
  stateDeduction : Corp.StateDeduction
  nonbusiness : List Allocated
  federal : Corp.Federal
  deriving Repr, ToJson, FromJson

structure Income where
  form2025 : Method
  qualified : Nat
  gross : Nat
  numerator : Nat
  denominator : Nat
  businessHere : Int
  allocatedHere : List Int
  corporation : Corp.Both
  deriving Repr, ToJson

def firm (a : Firm) : Except String Income := do
  let f := a.activities
  if !a.regularSingleEntityHasNexusAndBothStates || !a.factorsSameForTestAndDivision ||
      f.daysInYear != 365 || f.noBusinessDuringShortYear || gross a.grossReceipts == 0 ||
      a.nonbusiness.any (fun s => s.commercialDomicileHere != f.commerciallyDomiciledHere) ||
      Corp.nexus f != some true then
    throw "Reconcile commercial domicile, allocated receipts, nexus, factor scope and industry regulations"
  let some ratio := denominator a.grossReceipts 2025 f.property f.payroll f.sales
    | throw "Review any missing, invalid or nonstandard Schedule R factors"
  let some amount := singleSales (a.netBusiness+a.stateAdjustment) ratio
    | throw "Review apportionment fraction"
  let amounts ← a.nonbusiness.mapM (fun z =>
    match allocatedHere z with
    | some n => pure n
    | none => throw "Review nonbusiness allocations, values and situs")
  Corp.validate a.federal
  let company : Corp.Corporation2025 :=
    ⟨a.netBusiness,a.federalAdjustment,a.stateAdjustment,amounts.sum,
      (a.nonbusiness.map Allocated.net).sum-amounts.sum,a.stateDeduction,a.federal,
       {activities := f,bankOrFinancial := a.financial,apportionment := .singleSales}⟩
  let both := Corp.combine company amount true
  if a.federal.regularFTC > both.federal.regular then throw "Check regular FTC"
  let divisor := Nat.gcd ratio.here ratio.total
  return ⟨method a.grossReceipts 2025,qualified a.grossReceipts 2025,gross a.grossReceipts,
    ratio.here/divisor,ratio.total/divisor,amount,amounts,both⟩

def exampleFirm (farm : Nat) (bank : Bool) (intangible : Option Nat) : Firm :=
  let r : Revenue := if bank then ⟨0,0,1000000,0⟩ else ⟨farm,0,0,1000000-farm⟩
  let f := {Cases.regularCA with
    commerciallyDomiciledHere := false, sales := ⟨100000,1000000⟩,
    payroll := ⟨70000,100000⟩, property := ⟨40000,100000⟩}
  ⟨r,100000,0,0,true,true,f,bank,.currentLiabilityDeductible,
   (intangible.map holding).toList,Cases.regularUS⟩

theorem bank_change :
    let bank := (exampleFirm 0 true none).grossReceipts
    method bank 2024 = .equalThree ∧ method bank 2025 = .bySales := by decide +kernel

theorem farm_change :
    ((firm (exampleFirm 500000 false none)).toOption.map Income.businessHere = some 10000) ∧
      ((firm (exampleFirm 500001 false none)).toOption.map Income.businessHere = some 40000) := by decide +kernel

end TaxLaw.Multistate
