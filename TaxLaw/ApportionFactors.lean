import TaxLaw.ApportionIncome

namespace TaxLaw.Multistate
open SourceReading Lean
open California.Enterprise (Factor singleSales tangibleSaleHere)

/-- Use the same number of periods in both average values so
    the time denominator cancels before applying the factor. -/
structure Valued where
  originalOwnedCost : Nat
  rentAnnual : Nat
  subrentAnnual : Nat

def factorValue (p : Valued) := p.originalOwnedCost+8*(p.rentAnnual-p.subrentAnnual)

def ownershipOrRent : Article "CA:25130" :=
  ⟨direct (fun v => v.subrentAnnual ≤ v.rentAnnual) factorValue⟩

structure Observed where
  monthlyRequiredReasonablyByFTB : Bool
  monthCount : Nat
  datedAggregateValues : List Factor

def aggregate (xs : List Factor) : Factor :=
  ⟨(xs.map Factor.here).sum,(xs.map Factor.total).sum⟩

def observations (j : Observed) :=
  0 < j.monthCount && j.monthCount ≤ 12 && j.datedAggregateValues.length ==
    (if j.monthlyRequiredReasonablyByFTB then j.monthCount else 2) &&
    j.datedAggregateValues.all (fun a => a.here ≤ a.total)

def propertyMean : Article "CA:25131" :=
  ⟨direct observations (fun x => (aggregate x.datedAggregateValues,x.datedAggregateValues.length))⟩
def propertyFactor : Article "CA:25129" :=
  ⟨direct observations (fun x => aggregate x.datedAggregateValues)⟩

theorem total_factor (xs : List Factor) (valid : ∀ x ∈ xs, x.here ≤ x.total) :
    (aggregate xs).here ≤ (aggregate xs).total := by
  induction xs with
  | nil => simp [aggregate]
  | cons a rest ih =>
    have h := ih (fun b hb => valid b (List.mem_cons_of_mem _ hb))
    have k := valid a (List.mem_cons_self ..)
    simp only [aggregate,List.map_cons,List.sum_cons] at *; omega

inductive Place where | here | otherWorkedState | other | absent
  deriving DecidableEq

structure Pay where
  amount : Nat
  workedHere : Bool
  workedOutside : Bool
  outsideIncidental : Bool
  operations : Place
  directedFrom : Place
  residesHere : Bool

def workBase (p : Pay) := if p.operations = .absent then p.directedFrom else p.operations

def paidHere (p : Pay) :=
  p.workedHere && (!p.workedOutside || p.outsideIncidental || workBase p == .here ||
    (workBase p != .otherWorkedState && p.residesHere))

def payrollAssignment : Article "CA:25133" := ⟨direct (fun _ => true) paidHere⟩
def payrollValues (xs : List Pay) : Factor :=
  ⟨((xs.filter paidHere).map Pay.amount).sum,(xs.map Pay.amount).sum⟩
def payroll : Article "CA:25132" := ⟨direct (fun _ => true) payrollValues⟩

theorem residence_not_sufficient (p : Pay) (away : p.workedHere = false) :
    paidHere p = false := by simp [paidHere,away]

/-- Split into multiple disjoint receipts when a service benefit
    or intangible use spans multiple states. For post-2010
    destination taxability, check *any* combined group member. -/
inductive WhereSold where
  | goods (toUS destinationHere shipsFromHere anyMemberTaxableAtDestination : Bool)
  | service (benefitHere : Bool)
  | intangible (usedHere : Bool)
  | marketable (customerHere : Bool)
  | realEstate (landHere : Bool)
  | rentedTangible (propertyHere : Bool)
  deriving DecidableEq, ToJson, FromJson, Repr

def physical : WhereSold → Bool
  | .goods .. => true
  | _ => false

def assigned : WhereSold → Bool
  | .goods fed here ships taxable => tangibleSaleHere fed here ships taxable
  | .service b | .intangible b | .marketable b | .realEstate b | .rentedTangible b => b

def routeSales : Article "CA:25135" := ⟨direct physical assigned⟩
def marketSales : Article "CA:25136" := ⟨direct (fun p => !physical p) assigned⟩

theorem throwback_group (x : Bool) :
    assigned (.goods false false true x) = !x ∧
      assigned (.goods true true false x) = false := by cases x <;> decide

def networkGroup (singleAndMember : Bool) (network06 cable06 expenditure : Nat) :=
  singleAndMember && expenditure ≥ 250000000 && cable06 ≤ network06 && 2*cable06 > network06

structure Sale where
  amount : Nat
  amountOutsideNetIncome : Nat
  route : WhereSold
  qualifiesForHalf : Bool
  deriving Repr, ToJson, FromJson

def netPart (z : Sale) := z.amount-z.amountOutsideNetIncome
def eligibleSales : Article "CA:25128.9" :=
  ⟨direct (fun z => z.amountOutsideNetIncome ≤ z.amount) netPart⟩

def salesTimesTwo (x : Sale) : Factor :=
  let z := netPart x
  let first := if assigned x.route then (if x.qualifiesForHalf then z else 2*z) else 0
  ⟨first,2*z⟩

def groupSales (s : List Sale) := aggregate (s.map salesTimesTwo)
def salesFactor : Article "CA:25134" := ⟨direct (fun _ => true) groupSales⟩

structure Network where
  singleSalesQualifiedMember : Bool
  allNetwork2006 : Nat
  cable2006 : Nat
  investmentCA : Nat
  networkService : Bool
  customerPremisesEquipment : Bool
  sale : Sale

def reduced (x : Network) :=
  networkGroup x.singleSalesQualifiedMember x.allNetwork2006 x.cable2006 x.investmentCA &&
    x.networkService && !x.customerPremisesEquipment && !physical x.sale.route

def cable : Article "CA:25136.1" :=
  ⟨direct (fun x : Network => x.singleSalesQualifiedMember) (fun x => salesTimesTwo {x.sale with qualifiesForHalf := reduced x})⟩

theorem reduction_local (s : Sale) (here : assigned s.route = true) :
    2*(salesTimesTwo {s with qualifiesForHalf := true}).here = (salesTimesTwo {s with qualifiesForHalf := false}).here ∧
    (salesTimesTwo {s with qualifiesForHalf := true}).total = 2*netPart s := by simp [salesTimesTwo,here,netPart]

end TaxLaw.Multistate
