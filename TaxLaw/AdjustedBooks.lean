import TaxLaw.StatementYear

namespace TaxLaw.Alt
open Lean SourceReading

/-! §56A. The three bases are distinct even when the statement
    amounts happen to match. Comparison groups must supply their
    own consolidated, eliminations-adjusted statements. -/
inductive Basis where
  | liability | group52 | worldwide
  deriving DecidableEq, Repr

structure Plan where
  definedBenefit : Bool
  pension401andExempt : Bool
  multiemployer : Bool
  qualifiedForeign : Bool
  postemploymentNonpension : Bool
  deriving Repr, ToJson, FromJson

def coveredPlan (p : Plan) :=
  p.qualifiedForeign || (p.definedBenefit &&
    ((p.pension401andExempt && !p.multiemployer) || p.postemploymentNonpension))

def spectrum (carrierUse : Bool) (acquiredYYYYMMDD : Nat) :=
  carrierUse && 20071231 < acquiredYYYYMMDD && acquiredYYYYMMDD < 20220816

/-- Each entry replaces or removes an item already reflected in the
    applicable financial statement. Delta signs follow income.
    Prerequisites, amounts and timing are verified outside this model. -/
inductive Item where
  | periodAndGroup (adjustment : Int)
  | otherStock (book reducedDividends otherTaxExcluding951and951A : Int)
  | partnership (book distributiveAFSI : Int)
  | foreign882 (adjustment : Int)
  | federalTax (expense : Int)
  | foreignIncomeTax (expense : Int) (exceptionWithoutElection : Bool)
  | disregarded (notOtherwiseCounted : Int)
  | patronage1382 (notOtherwiseDeducted : Nat)
  | alaskaDistAndCostRecovery (atProperTime : Int)
  | payment48Dor6417 (bookIncome : Nat)
  | mortgageServicing (deferred released : Nat)
  | benefit (plan : Plan) (book taxNet : Int)
  | unrelated511 (excessOver513and514 : Int)
  | depreciation168 (bookExpense allowed167 : Nat)
  | drilling263 (bookDepletion deduction : Nat)
  | wireless197 (inUse : Bool) (acquired bookAmortization allowed : Nat)
  | otherRequired (delta : Int)
  deriving Repr, ToJson, FromJson

def delta (year : Nat) (method : Basis) (elect : Bool) : Item → Int
  | .periodAndGroup n | .otherRequired n | .disregarded n | .alaskaDistAndCostRecovery n => n
  | .otherStock b d i => d+i-b
  | .partnership b share => if method = .liability then share-b else 0
  | .foreign882 n => if method = .worldwide then 0 else n
  | .federalTax n => n
  | .foreignIncomeTax n special => if !elect && special then 0 else n
  | .patronage1382 n | .payment48Dor6417 n => -(n:Int)
  | .mortgageServicing d r => (r:Int)-d
  | .benefit p b t => if coveredPlan p && method == .liability then t-b else 0
  | .unrelated511 n => -n
  | .depreciation168 b t => (b:Int)-t
  | .drilling263 b t => if 2026 ≤ year then (b:Int)-t else 0
  | .wireless197 inUse date b t => if spectrum inUse date then (b:Int)-t else 0

theorem drilling_date (book allowed : Nat) (e : Bool) (m : Basis) :
    delta 2025 m e (.drilling263 book allowed) = 0 ∧
    delta 2026 m e (.drilling263 book allowed) = (book:Int)-allowed := by simp [delta]

theorem two_tests (b t : Int) (p : Plan) (e : Bool) :
    delta 2025 .group52 e (.benefit p b t) = 0 ∧
    delta 2025 .worldwide e (.partnership b t) = 0 ∧
    delta 2025 .liability e (.partnership b t) = t-b := by simp [delta]

def cfc (shares : List Int) (prior : Nat) : Nat × Nat :=
  let net := shares.sum-prior
  (net.toNat,(-net).toNat)

theorem cfc_carry (xs : List Int) (balance : Nat) :
    let z := cfc xs balance
    (z.1:Int)-z.2 = xs.sum-balance ∧ (z.1 = 0 ∨ z.2 = 0) := by
  simp only [cfc]; omega

def fsloss (vintages : List Corp.Loss) :=
  ((vintages.filter (fun x => x.year ≥ 2020 && x.year < 2025)).map Corp.Loss.remaining).sum

structure StatementInput where
  applicable : Statement
  net : Int
  items : List Item
  proRataCFCIncome : List Int
  priorNegativeCFC : Nat
  fsLosses : List Corp.Loss
  electFTC : Bool
  completeAllocationsElectionsAndAdjustments : Bool
  deriving Repr, ToJson, FromJson

def mayUse (x : StatementInput) :=
  x.completeAllocationsElectionsAndAdjustments && x.applicable != .absent &&
  (x.fsLosses.map Corp.Loss.year).eraseDups.length == x.fsLosses.length &&
  x.fsLosses.all (fun l => l.year ≥ 2020 && l.year < 2025)

structure Books where
  deltas : List Int
  cfcNow : Nat
  cfcNext : Nat
  beforeLoss : Int
  usedLoss : Nat
  afterLoss : Int
  nextLoss : Nat
  deriving DecidableEq, Repr, ToJson

def income (m : Basis) (x : StatementInput) : Books :=
  let changes := x.items.map (delta 2025 m x.electFTC)
  let share := if m = .worldwide then (0,0) else cfc x.proRataCFCIncome x.priorNegativeCFC
  let a := x.net+changes.sum+share.1
  let carry := fsloss x.fsLosses
  let used := if m = .liability then min carry (Corp.eighty a.toNat) else 0
  ⟨changes,share.1,share.2,a,used,a-used,if m = .liability then carry-used+(-a).toNat else 0⟩

def afsi : Article "US:56A" := ⟨direct mayUse (income .liability)⟩

theorem carry_and_limit (x : StatementInput) :
    let a := income .liability x
    a.usedLoss + a.nextLoss = fsloss x.fsLosses + (-a.beforeLoss).toNat ∧
      5*a.usedLoss ≤ 4*a.beforeLoss.toNat+2 ∧
      (income .group52 x).usedLoss = 0 ∧ (income .worldwide x).cfcNow = 0 := by
  simp [income,Corp.eighty]; omega

end TaxLaw.Alt
