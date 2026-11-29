import TaxLaw.PartnerProfit

namespace TaxLaw.FirmPartner
open Lean SourceReading
open California (Date)

/-- §§752(a)–(c), with economic risk, nonrecourse tiers and
    contemporaneous liabilities already allocated. -/
structure Liabilities where
  shareBefore : Nat
  shareAfter : Nat
  personalAssumes : Nat
  firmAssumes : Nat
  deriving Repr, FromJson, ToJson

def movement (p : Liabilities) : Int :=
  (p.shareAfter:Int) + p.personalAssumes - p.shareBefore - p.firmAssumes

def liabilities : Article "US:752" :=
  ⟨direct (fun _ => true) (fun p => ((movement p).toNat, (-(movement p)).toNat))⟩

structure Deposit where
  money : Nat
  cost : Nat
  value : Nat
  investmentCompany351 : Bool
  debt : Liabilities
  qualifyingContributionNoOtherException : Bool
  deriving Repr, FromJson, ToJson

def recognizedAtEntry (x : Deposit) := if x.investmentCompany351 then x.value-x.cost else 0
def inside (x : Deposit) := x.cost+recognizedAtEntry x
def contributedBasis (x : Deposit) := x.money+inside x

def entry : Article "US:721" := ⟨checked Deposit.qualifyingContributionNoOtherException
  Deposit.investmentCompany351 (fun _ => 0) (fun x => x.value-x.cost) recognizedAtEntry (fun _ _ => rfl)⟩
def interestCost : Article "US:722" := ⟨direct Deposit.qualifyingContributionNoOtherException contributedBasis⟩
def propertyCost : Article "US:723" := ⟨direct Deposit.qualifyingContributionNoOtherException inside⟩

structure Contribution where
  recognizedAtTransfer : Nat
  mortgageNetAssumedByOthers : Int
  moneyExcessGain : Nat
  insideCost : Nat
  outsideCost : Nat
  deriving DecidableEq, Repr, ToJson

def invest (x : Deposit) :=
  let signed := (contributedBasis x:Int) + movement x.debt
  Contribution.mk (recognizedAtEntry x) (-movement x.debt) (-signed).toNat (inside x) signed.toNat

def fund (x : Deposit) : Except String Contribution := do
  if !x.qualifyingContributionNoOtherException then
    throw "Only contributions of property for an interest after review of disguised sales, foreign rules and attributed liabilities"
  return invest x

theorem reconciliation (x : Deposit) :
    let q := invest x
    (q.outsideCost:Int) - q.moneyExcessGain = x.money+(q.insideCost:Int)+movement x.debt ∧
    (q.moneyExcessGain > 0 → q.outsideCost = 0) := by simp only [invest,contributedBasis]; omega

def mortgage (n : Nat) : Deposit := ⟨0,8000,20000,false,⟨0,n/5,0,n⟩,true⟩
theorem publication_mortgage :
    invest (mortgage 4000) = ⟨0,3200,0,8000,4800⟩ ∧
    invest (mortgage 12000) = ⟨0,9600,1600,8000,0⟩ := by decide +kernel

inductive Origin where | receivable | inventory | capital | other
  deriving DecidableEq, Repr, ToJson, FromJson

def before (day origin : Date) (years : Nat) :=
  day.stamp ≥ origin.stamp && day.stamp < (ISO.afterMonths origin (12*years)).stamp

structure Property where
  kindAtTransfer : Origin
  on : Date
  later : Date
  /-- Original or substituted basis, other than §351 C stock. -/
  sameOrSubstitute : Bool
  builtInCapitalLoss : Nat
  dispositionResult : Int
  deriving Repr, FromJson, ToJson

def ordinaryOnLater (p : Property) :=
  p.sameOrSubstitute && (p.kindAtTransfer == .receivable ||
    (p.kindAtTransfer == .inventory && before p.later p.on 5))

def later (p : Property) :=
  let special := p.sameOrSubstitute && p.kindAtTransfer == .capital && before p.later p.on 5
  let ordinary := if ordinaryOnLater p then p.dispositionResult else 0
  let capitalLoss := if special then min p.builtInCapitalLoss (-p.dispositionResult).toNat else 0
  (ordinary,capitalLoss,p.dispositionResult-ordinary+capitalLoss)

def inFirm : Article "US:724" := ⟨direct
  (fun p => p.on.valid && p.later.valid && p.later.stamp ≥ p.on.stamp && (ISO.afterMonths p.on 60).valid) later⟩
/-- Inventory here means a later sale or exchange. Pub 541 ends
    that special treatment only after more than five years. -/
def inOwnerHands : Article "US:735" :=
  ⟨direct (fun p : Property => p.on.valid && p.later.valid && p.later.stamp ≥ p.on.stamp &&
      (p.kindAtTransfer != .inventory || (ISO.afterMonths p.on 60).valid))
    (fun p => p.sameOrSubstitute && (p.kindAtTransfer == .receivable ||
       (p.kindAtTransfer == .inventory && p.later.stamp ≤ (ISO.afterMonths p.on 60).stamp)))⟩

/-- §704(c)(1)(B) amount under the selected method determined
    at current FMV. The replacement amount exempt under §704(c)(2)
    must be determined under the applicable regulations. -/
structure Mixing where
  transfer : Date
  distributed : Date
  sameOwner : Bool
  gainLossAssignedAtFairValue : Int
  qualifiedReplacement : Option Date
  dueWithExtension : Date
  qualifyingExemptAmount : Nat
  deriving Repr, ToJson, FromJson

def replaceable (t : Mixing) := t.qualifiedReplacement.any (fun d =>
  d.stamp ≥ t.distributed.stamp && d.stamp ≤ t.dueWithExtension.stamp &&
    civilDay d ≤ civilDay t.distributed+180)
def precontribution (x : Mixing) : Int :=
  if x.sameOwner || !before x.distributed x.transfer 7 then 0 else
  let amount := x.gainLossAssignedAtFairValue
  let left := amount.natAbs-(if replaceable x then x.qualifyingExemptAmount else 0)
  if amount < 0 then -(left:Int) else (left:Int)

structure InterestBasis where
  openingAfterDebtAdjustments : Nat
  federalOrLocalTaxableGains : Nat
  taxFree : Nat
  depletionAboveBasis : Nat
  section733Reductions : Nat
  nondeductibleNoncapital : Nat
  cappedWellsDepletion : Nat
  lossesIncludingLimitedCharityAndForeignTax : Nat
  appreciationCharityExcess : Nat

def available (x : InterestBasis) :=
  x.openingAfterDebtAdjustments + x.federalOrLocalTaxableGains+x.taxFree+x.depletionAboveBasis -
    x.section733Reductions-x.nondeductibleNoncapital-x.cappedWellsDepletion

def lossResult (x : InterestBasis) :=
  let loss := x.lossesIncludingLimitedCharityAndForeignTax
  (min loss (available x) + x.appreciationCharityExcess,loss-available x, available x-loss)

def basis : Article "US:705" := ⟨direct (fun _ => true) (fun x => (lossResult x).2.2)⟩

inductive AllocationIssue where
  | agreement (ratio : Assignment) (value : Int)
  | contributedToOther (x : Mixing)
  | preexistingLoss (contributor : Bool) (basis originalValue : Nat)
  | loss (b : InterestBasis)
def shareIssue : AllocationIssue → Int
  | .agreement p n => allocated p n
  | .contributedToOther m => precontribution m
  | .preexistingLoss origin cost fmv => if origin then cost else min cost fmv
  | .loss book => (lossResult book).1

def distributionRule : Article "US:704" := ⟨direct (fun _ => true) shareIssue⟩

theorem exempt_excess (x : InterestBasis) :
    (lossResult x).1+(lossResult x).2.1 =
      x.lossesIncludingLimitedCharityAndForeignTax+x.appreciationCharityExcess := by
  simp only [lossResult]; omega

end TaxLaw.FirmPartner
