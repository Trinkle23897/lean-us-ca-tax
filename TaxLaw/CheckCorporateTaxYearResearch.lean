import TaxLaw.CheckCorporateSalesDates
import TaxLaw.ResearchPaymentsAndOffsets

namespace TaxLaw.CheckCorporate.YearResearch
open Lean StatutoryCheck
open California (Date)

namespace Deduction

structure Facts where
  allowedPartVI : Nat
  withheldByPartIX : Nat
  independentlyAllowablePartVIII : Nat
  deriving Repr, ToJson, FromJson

def valid (_partEight : Bool) (x : Facts) : Bool :=
  x.withheldByPartIX ≤ x.allowedPartVI

def missing := "Disallowed portion within Part VI deductions"

def result (partEight : Bool) (x : Facts) : Nat :=
  x.allowedPartVI - x.withheldByPartIX + if partEight then x.independentlyAllowablePartVIII else 0

def Terms (partEight : Bool) (x : Facts) (z : Nat) : Prop :=
  z + min x.withheldByPartIX x.allowedPartVI =
    x.allowedPartVI + if partEight then x.independentlyAllowablePartVIII else 0

theorem effect (partEight : Bool) (x : Facts) (z : Nat) : result partEight x = z ↔ Terms partEight x z := by
  unfold Terms result
  omega

def run (partEight : Bool) (x : Facts) :=
  requireFacts (valid partEight x) missing
    (assess true false (result partEight x))

def Law (partEight : Bool) (x : Facts) (y : Outcome Nat) :=
  Supported (valid partEight x) missing
    (Determination True False (Terms partEight x) y) y

theorem agrees (partEight : Bool) (x : Facts) (y : Outcome Nat) : run partEight x = y ↔ Law partEight x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect partEight x) y

def regime (partEight : Bool) : Rule := rule (Law partEight) (run partEight) (agrees partEight) ⟨2800,300,650⟩


end Deduction


namespace Experiment

inductive Area where
  | us | puertoRico | usPossession | abroad
  deriving Repr, DecidableEq, ToJson, FromJson
inductive Cost where
  | research | softwareDevelopment | section167Or611Allowance | landAcquisitionOrImprovement
  | depreciableOrDepletableAcquisitionOrImprovement | mineralInquiry | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive Method where
  | expense
  | defer (months : Nat) (benefitMonth : Option Nat)
  | elect59 (portion : Nat)
  deriving Repr, ToJson, FromJson

structure Facts where
  area : Area
  cost : Cost
  business : Bool
  afterCredit : Nat
  method : Method
  deferrableCapital : Bool
  timelyElectionUnderAuthorizedMethod : Bool
  foreignDisposition : Option Date
  wagesOrSupplies41b2 : Bool
  deriving Repr, ToJson, FromJson

structure Result where
  domesticFor41d1A : Bool
  immediate174A : Nat
  amortization174Or174Ac : Nat
  elected59eDeduction : Nat
  researchDeductibleThisYear : Nat
  excluding144WagesOrSupplies : Nat
  foreignNoDispositionDeduction : Bool
  postMay12NoProceedsReduction : Bool
  deriving Repr, ToJson, DecidableEq

def qualifying (x : Facts) :=
  x.business && (x.cost == .research || x.cost == .softwareDevelopment ||
    x.cost == .section167Or611Allowance)

def Qualifying (x : Facts) :=
  x.business ∧ (x.cost = .research ∨ x.cost = .softwareDevelopment ∨
    x.cost = .section167Or611Allowance)

def available (x : Facts) := match x.method with
  | .expense => true
  | .defer months benefit => x.area != Area.abroad && x.deferrableCapital &&
      x.timelyElectionUnderAuthorizedMethod && 60 ≤ months &&
      benefit.all (fun m => 1 ≤ m && m ≤ 12)
  | .elect59 n => x.area != Area.abroad && x.timelyElectionUnderAuthorizedMethod &&
      n ≤ x.afterCredit

def direct (x : Facts) :=
  if x.area == .abroad then 0 else
    match x.method with
    | .defer .. => 0
    | .expense => x.afterCredit
    | .elect59 n => x.afterCredit-n

def periodic (x : Facts) :=
  if x.area == .abroad then Research.recognized x.afterCredit 180 6 else
    match x.method with
    | .defer months (some m) => Research.recognized x.afterCredit months (13-m)
    | _ => 0

def elected (x : Facts) :=
  match x.method with
  | .elect59 n => Research.recognized n 10 1
  | _ => 0

def valid (x : Facts) : Bool :=
  available x && x.foreignDisposition.all (fun d => salesYear d && x.area == .abroad)

def missing := "2025 calendar-year evidence for the disposition and any effective cost recovery election"

def result (x : Facts) : Result :=
  ⟨x.area != Area.abroad, direct x, periodic x, elected x, direct x + periodic x,
    if x.wagesOrSupplies41b2 then direct x else 0, x.foreignDisposition.isSome,
    x.foreignDisposition.any (fun d => d.stamp > 20250512)⟩

def Terms (x : Facts) (z : Result) : Prop :=
  (z.domesticFor41d1A ↔ x.area ≠ .abroad) ∧
  (if x.area = .abroad then z.immediate174A = 0 ∧
     z.amortization174Or174Ac = Research.recognized x.afterCredit 180 6
   else match x.method with
   | .expense => z.immediate174A = x.afterCredit ∧ z.amortization174Or174Ac = 0
   | .defer n start => z.immediate174A = 0 ∧ z.amortization174Or174Ac =
       match start with
       | none => 0
       | some m => Research.recognized x.afterCredit n (13-m)
   | .elect59 n => z.immediate174A + min n x.afterCredit = x.afterCredit ∧
       z.amortization174Or174Ac = 0) ∧
  z.elected59eDeduction = elected x ∧
  z.researchDeductibleThisYear = z.immediate174A + z.amortization174Or174Ac ∧
  z.excluding144WagesOrSupplies = (if x.wagesOrSupplies41b2 then z.immediate174A else 0) ∧
  (z.foreignNoDispositionDeduction ↔ x.foreignDisposition.isSome) ∧
  (z.postMay12NoProceedsReduction ↔ ∃ d, x.foreignDisposition = some d ∧ d.stamp > 20250512)

theorem effect (x : Facts) (z : Result) : result x = z ↔ Terms x z := by
  cases z
  cases d : x.foreignDisposition <;> cases h : x.method <;>
    simp [result,Terms,direct,periodic,h,d] <;> grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess (qualifying x) (x.area == .abroad) (result x))

def Law (x : Facts) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination (Qualifying x) (x.area = .abroad) (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp [qualifying,Qualifying,or_assoc]) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨.us,.softwareDevelopment,true,60000,.defer 60 (some 7),true,true,none,false⟩
def disposed (day : Nat) : Facts :=
  ⟨.abroad,.research,true,180000,.expense,false,false,some ⟨2025,5,day⟩,false⟩

theorem disposal_timing :
    (result (disposed 12)).postMay12NoProceedsReduction = false ∧
    run (disposed 13) = .special ⟨false,0,6000,0,6000,0,true,true⟩ := by decide +kernel

end Experiment


namespace Basis

structure Facts where
  allowedAndReducedTax : Nat
  allowableThrough2025 : Nat
  adjustmentAlreadyMade : Nat
  deriving Repr, ToJson, FromJson

def valid (x : Facts) : Bool :=
  x.adjustmentAlreadyMade ≤ max x.allowedAndReducedTax x.allowableThrough2025

def missing := "Prior adjustments within cumulative statutory adjustment"

def result (x : Facts) : Nat :=
  max x.allowedAndReducedTax x.allowableThrough2025 - x.adjustmentAlreadyMade

def Terms (x : Facts) (z : Nat) : Prop :=
  z = 0 ∧ x.allowedAndReducedTax ≤ x.adjustmentAlreadyMade ∧
    x.allowableThrough2025 ≤ x.adjustmentAlreadyMade ∨
  (z + x.adjustmentAlreadyMade ≥ x.allowableThrough2025 ∧
   z + x.adjustmentAlreadyMade ≥ x.allowedAndReducedTax ∧
   (z + x.adjustmentAlreadyMade = x.allowableThrough2025 ∨
    z + x.adjustmentAlreadyMade = x.allowedAndReducedTax))

theorem effect (x : Facts) (z : Nat) : result x = z ↔ Terms x z := by
  unfold result Terms
  omega

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : Facts) (y : Outcome Nat) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Nat) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨500,900,300⟩


end Basis


namespace Software

structure Facts where
  yearsExisted : Nat
  periodYears : Nat
  ordinaryGross : Nat
  earlierGross : Nat
  allocable162ExcludingSpecificDeductions : Nat
  allocable174 : Nat
  allocable174A : Nat
  allocable195 : Nat
  earlierAllocable : Nat
  deriving Repr, ToJson, FromJson

def current (x : Facts) :=
  x.allocable162ExcludingSpecificDeductions + x.allocable174 + x.allocable174A + x.allocable195

def valid (x : Facts) : Bool :=
  x.yearsExisted > 0 && x.periodYears == min 5 x.yearsExisted &&
  (x.periodYears > 1 || (x.earlierGross == 0 && x.earlierAllocable == 0))

def missing := "Complete five-tax-year or shorter existence totals"

def result (x : Facts) : Bool :=
  4 * current x ≥ x.ordinaryGross || 4 * (current x + x.earlierAllocable) ≥ x.ordinaryGross + x.earlierGross

def Terms (x : Facts) (z : Bool) : Prop :=
  z ↔ x.ordinaryGross ≤ 4 * current x ∨
      x.ordinaryGross + x.earlierGross ≤ 4 * current x + 4 * x.earlierAllocable

theorem effect (x : Facts) (z : Bool) : result x = z ↔ Terms x z := by
  cases z <;> simp [result,Terms] <;> omega

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : Facts) (y : Outcome Bool) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Bool) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨2,2,500,300,50,0,70,0,80⟩


end Software


namespace TemporaryAllocation



def valid (x : Date) : Bool :=
  salesYear x

def missing := "A taxable year beginning in 2025"

def result (x : Date) : Bool :=
  decide (x.stamp ≤ 19940801)

def Terms (x : Date) (z : Bool) : Prop :=
  z ↔ x.stamp < 19940802

theorem effect (x : Date) (z : Bool) : result x = z ↔ Terms x z := by
  cases z <;> simp [result,Terms] <;> omega

def run (x : Date) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : Date) (y : Outcome Bool) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : Date) (y : Outcome Bool) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨2025,1,1⟩
theorem allocation_closed (x : Date) (h : salesYear x) :
    run x = .ordinary false := by
  have : ¬ x.stamp ≤ 19940801 := by simp [salesYear] at h; omega
  simp [run,valid,h,assess,requireFacts,result,this]

end TemporaryAllocation

namespace Offset
open ExpenseLaw (coordinated)
def execute (x : Research.Offset) := assess true x.timelyReducedCreditElection
  (coordinated .federal (.regular,x))
def Statute (x : Research.Offset) (z : Outcome Research.Coordination) :=
  Determination True x.timelyReducedCreditElection
    (fun v => (x.timelyReducedCreditElection ∧ v.reducesExpense=0 ∧
      v.earned=(x.gross*7900+5000)/10000) ∨ (¬x.timelyReducedCreditElection ∧
      v.reducesExpense=x.gross ∧ v.earned=x.gross)) z
theorem agrees (x : Research.Offset) (z : Outcome Research.Coordination) :
    execute x = z ↔ Statute x z := by
  apply determines (by simp) Iff.rfl
  intro v
  simpa [ExpenseLaw.retainBP] using ExpenseLaw.reduce_credit_or_cost .federal (.regular,x) v
def regime : Rule := rule Statute execute agrees ⟨500,true⟩
end Offset
end TaxLaw.CheckCorporate.YearResearch
