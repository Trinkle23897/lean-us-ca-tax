import TaxLaw.CheckCorporateSalesDates

namespace TaxLaw.CheckCorporate.EnergyClaimYears
open Lean StatutoryCheck
open California (Date)
inductive Source where
  | component45X | facility45Y | facilityOrStorage48E | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Disallowance where
  taxYearStart : Date
  category : Source
  deniedBecauseRatioOverstated : Bool
  deriving Repr, ToJson, FromJson
def applies (x : Disallowance) :=
  x.taxYearStart.stamp > 20250704 && x.category != Source.other && x.deniedBecauseRatioOverstated
def Amended (x : Disallowance) :=
  x.deniedBecauseRatioOverstated ∧ x.category ≠ .other ∧ x.taxYearStart.stamp ≥ 20250705

theorem amended (x : Disallowance) : applies x ↔ Amended x := by
  simp [applies,Amended]; grind

def laterYear : Disallowance := ⟨⟨2025,9,1⟩,.component45X,true⟩

namespace Threshold

structure Facts where
  credit : Disallowance
  corporationOtherThanSOrPHC : Bool
  takes199A : Bool
  requiredTax : Nat
  understatement : Nat
  attributablePenalizableUnderpayment : Nat
  deriving Repr, ToJson, FromJson

def percent (x : Facts) :=
  if applies x.credit then 1
  else if x.takes199A && !x.corporationOtherThanSOrPHC then 5 else 10

def thresholdCents (x : Facts) :=
  let fractional := percent x * x.requiredTax
  if x.corporationOtherThanSOrPHC then min 1000000000 (max 1000000 fractional)
  else max 500000 fractional

structure Result where
  appliedPercent : Nat
  substantial : Bool
  penaltyCents : Nat
  deriving Repr, DecidableEq, ToJson

def Substantial (x : Facts) : Prop :=
  let above := 100*x.understatement > percent x * x.requiredTax
  if x.corporationOtherThanSOrPHC then
    (above ∧ x.understatement > 10000) ∨ x.understatement > 10000000
  else above ∧ x.understatement > 5000
theorem substantial (x : Facts) :
    100*x.understatement > thresholdCents x ↔ Substantial x := by
  simp only [Substantial,thresholdCents]; split <;> omega

def valid (x : Facts) : Bool :=
  salesYear x.credit.taxYearStart

def missing := "Taxable year beginning in 2025"

def result (x : Facts) : Result :=
  let exceeds := decide (100*x.understatement > thresholdCents x)
  ⟨percent x,exceeds,if exceeds then 20*x.attributablePenalizableUnderpayment else 0⟩

def Terms (x : Facts) (z : Result) : Prop :=
  z.appliedPercent = (if applies x.credit then 1
    else if x.corporationOtherThanSOrPHC ∨ ¬x.takes199A then 10 else 5) ∧
  (z.substantial ↔ Substantial x) ∧
  z.penaltyCents = (if z.substantial then 20*x.attributablePenalizableUnderpayment else 0)

theorem effect (x : Facts) (z : Result) : result x = z ↔ Terms x z := by
  cases z; simp [result,Terms,percent,←substantial]; grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true (applies x.credit) (result x))

def Law (x : Facts) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination True (Amended x.credit) (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (amended x.credit) (effect x) y

def regime : Rule := rule Law run agrees ⟨laterYear,true,false,8000000,85000,85000⟩
theorem margin :
    run ⟨laterYear,false,true,1000000,10000,10000⟩ = .special ⟨1,false,0⟩ ∧
    run ⟨laterYear,false,true,1000000,10001,9000⟩ = .special ⟨1,true,180000⟩ := by decide +kernel

end Threshold


namespace Deficiency

structure Facts where
  yearStart : Date
  returnFiled : Date
  causedByErrorUnder7701a52 : Bool
  deriving Repr, ToJson, FromJson

def valid (x : Facts) : Bool :=
  salesYear x.yearStart && x.returnFiled.valid && x.yearStart.stamp ≤ x.returnFiled.stamp

def missing := "2025 taxable year and return filing date as determined under §6501(b)"

def result (x : Facts) : (Date × Nat) :=
  (x.returnFiled, if x.yearStart.stamp > 20250704 && x.causedByErrorUnder7701a52 then 6 else 3)

def Terms (x : Facts) (z : (Date × Nat)) : Prop :=
  z.1 = x.returnFiled ∧
    (if ¬x.causedByErrorUnder7701a52 ∨ x.yearStart.stamp ≤ 20250704 then z.2 = 3 else z.2 = 6)

theorem effect (x : Facts) (z : (Date × Nat)) : result x = z ↔ Terms x z := by
  cases z; simp [result,Terms]; grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : Facts) (y : Outcome (Date × Nat)) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome (Date × Nat)) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨⟨2025,7,5⟩,⟨2026,11,1⟩,true⟩


end Deficiency


namespace Supplier

structure Facts where
  issued : Date
  under7701a52DiiiIIbb : Bool
  actualOrReasonableKnowledgeOfUse : Bool
  actualOrReasonableKnowledgeOfError : Bool
  pfeOrDirectCostMisstatement : Bool
  causedDisallowanceAndUnderstatement : Bool
  credit : Disallowance
  requiredTax : Nat
  understatement : Nat
  solelyAttributableUnderpayment : Nat
  reasonableCauseEstablishedToSecretary : Bool
  willfulNeglect : Bool
  deriving Repr, ToJson, FromJson

def culpable (x : Facts) :=
  x.under7701a52DiiiIIbb && x.actualOrReasonableKnowledgeOfUse &&
    x.actualOrReasonableKnowledgeOfError && x.pfeOrDirectCostMisstatement &&
    x.causedDisallowanceAndUnderstatement && x.credit.category != Source.other &&
    x.credit.deniedBecauseRatioOverstated
def excuse (x : Facts) := x.reasonableCauseEstablishedToSecretary && !x.willfulNeglect
def sufficient (x : Facts) := decide (20*x.understatement > min x.requiredTax 2000000)

def valid (x : Facts) : Bool :=
  salesYear x.credit.taxYearStart && x.issued.valid

def missing := "Issue date, 2025 taxable year and separately computed understatement and underpayment"

def result (x : Facts) : Nat :=
  if excuse x then 0 else max 500000 (10*x.solelyAttributableUnderpayment)

def Terms (x : Facts) (z : Nat) : Prop :=
  if excuse x then z = 0 else
    z = if x.solelyAttributableUnderpayment < 50000 then 500000
        else 10*x.solelyAttributableUnderpayment

theorem effect (x : Facts) (z : Nat) : result x = z ↔ Terms x z := by
  unfold result Terms; grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess (x.issued.stamp > 20251231 && culpable x && sufficient x) (excuse x) (result x))

def Law (x : Facts) (y : Outcome Nat) :=
  Supported (valid x) missing
    (Determination (x.issued.stamp > 20251231 ∧ x.under7701a52DiiiIIbb ∧
      x.actualOrReasonableKnowledgeOfUse ∧ x.actualOrReasonableKnowledgeOfError ∧
      x.pfeOrDirectCostMisstatement ∧ x.causedDisallowanceAndUnderstatement ∧
      x.credit.deniedBecauseRatioOverstated ∧ x.credit.category ≠ Source.other ∧
      (x.understatement > 100000 ∨ 100*x.understatement > 5*x.requiredTax))
      (x.reasonableCauseEstablishedToSecretary ∧ ¬x.willfulNeglect) (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Nat) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp [culpable,sufficient]; grind) (by simp [excuse]) (effect x) y

def regime : Rule := rule Law run agrees ⟨⟨2026,2,28⟩,true,true,true,true,true,laterYear,850000,48000,45000,false,false⟩
theorem issue_date_controls :
    let x : Facts := ⟨⟨2025,12,31⟩,true,true,true,true,true,laterYear,800000,40001,34000,false,false⟩
    run x = .outside ∧
    run {x with issued := ⟨2026,1,1⟩} = .ordinary 500000 ∧
    run {x with issued := ⟨2026,1,1⟩, understatement := 40000} = .outside := by decide +kernel

theorem two_effective_dates :
    let e : Disallowance := ⟨⟨2025,6,1⟩,.facility45Y,true⟩
    applies e = false ∧
    run ⟨⟨2026,2,1⟩,true,true,true,true,true,e,800000,40001,34000,false,false⟩ = .ordinary 500000 := by
  decide +kernel
end Supplier


namespace PenaltyProcedure

inductive Penalty where
  | unreasonable6694a | willful6694b | preparer6695 | appraisal6695A | supplier6695B (date : Date)
  deriving Repr, DecidableEq, ToJson, FromJson
inductive Filing where
  | titleReturn | adjustment6227 | tracking6226 | refundOrCredit
  deriving Repr, ToJson, FromJson
structure Facts where
  penalty : Penalty
  relevantFiling : Filing
  filed : Date
  penaltyPaid : Option Date
  claim6694dFollowingFinalDetermination : Bool
  deriving Repr, ToJson, FromJson
inductive Refund where
  | unpaid | yearsFromPayment (date : Date) (years : Nat) | supersededBy6694d
  deriving Repr, DecidableEq, ToJson
structure Result where
  additionalPenaltyWithoutDeficiencyProcedures : Bool
  creditOrRefundUnderSecretaryRules : Bool
  assessOrSueWithoutAssessmentFromFiling : Date
  assessOrSueWithinYears : Option Nat
  refundWindow : Refund
  deriving Repr, DecidableEq, ToJson

def horizon : Penalty → Nat
  | .supplier6695B _ => 6
  | _ => 3

def covered : Penalty → Bool
  | .supplier6695B d => d.stamp > 20251231
  | _ => true

def under6694 : Penalty → Bool
  | .unreasonable6694a | .willful6694b => true
  | _ => false

def valid (x : Facts) : Bool :=
  x.filed.valid && x.penaltyPaid.all (·.valid) &&
    (match x.penalty with | .supplier6695B d => d.valid | _ => true)

def missing := "Filing and payment dates, and date of supplier certification when relevant"

def result (x : Facts) : Result :=
  let years := horizon x.penalty
  let refund := match x.penaltyPaid with
    | none => Refund.unpaid
    | some d => if under6694 x.penalty && x.claim6694dFollowingFinalDetermination
        then .supersededBy6694d else .yearsFromPayment d years
  ⟨true,true,x.filed,if x.penalty == .willful6694b then none else some years,refund⟩

def Terms (x : Facts) (z : Result) : Prop :=
  z.additionalPenaltyWithoutDeficiencyProcedures ∧ z.creditOrRefundUnderSecretaryRules ∧
    z.assessOrSueWithoutAssessmentFromFiling = x.filed ∧
    z.assessOrSueWithinYears = (match x.penalty with
       | .supplier6695B _ => some 6 | .willful6694b => none | _ => some 3) ∧
    z.refundWindow = (match x.penaltyPaid with
       | none => .unpaid
       | some d => if x.claim6694dFollowingFinalDetermination ∧ under6694 x.penalty
         then .supersededBy6694d else .yearsFromPayment d (horizon x.penalty))

theorem effect (x : Facts) (z : Result) : result x = z ↔ Terms x z := by
  cases z; cases p : x.penalty <;> cases d : x.penaltyPaid <;>
    simp [result,Terms,p,d,under6694,horizon] <;> grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess (covered x.penalty) (x.penalty == .willful6694b) (result x))

def Law (x : Facts) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination (∀ d, x.penalty = .supplier6695B d → d.stamp > 20251231) (x.penalty = .willful6694b) (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by cases x.penalty <;> simp [covered]) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨.appraisal6695A,.titleReturn,⟨2026,4,15⟩,some ⟨2026,10,2⟩,false⟩


end PenaltyProcedure


namespace Notice

inductive Role where
  | officer | corporateEmployee | partner | partnershipEmployee | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure Facts where
  role : Role
  dutyToPerformAct : Bool
  independentlyAPerson : Bool
  secretaryNotice : Bool
  demand : Bool
  contraryTaxReference : Bool
  deriving Repr, ToJson, FromJson

structure Result where
  includedInPerson : Bool
  payableOnNoticeAndDemand : Bool
  assessAndCollectLikeTaxes : Bool
  includedInReferenceToTax : Bool
  deriving Repr, DecidableEq, ToJson


def result (x : Facts) : Result :=
  ⟨x.independentlyAPerson || (x.role != Role.other && x.dutyToPerformAct),
    x.secretaryNotice && x.demand,true,!x.contraryTaxReference⟩

def Terms (x : Facts) (z : Result) : Prop :=
  (z.includedInPerson ↔ x.independentlyAPerson ∨ x.dutyToPerformAct ∧ x.role ≠ .other) ∧
   (z.payableOnNoticeAndDemand ↔ x.demand ∧ x.secretaryNotice) ∧
   z.assessAndCollectLikeTaxes ∧ (z.includedInReferenceToTax ↔ ¬x.contraryTaxReference)

theorem effect (x : Facts) (z : Result) : result x = z ↔ Terms x z := by
  cases z; simp [result,Terms]; grind

def run (x : Facts) :=
  assess true false (result x)

def Law (x : Facts) (y : Outcome Result) :=
  Determination True False (Terms x) y

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ Law x y := by
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨.officer,true,false,true,false,false⟩


end Notice


namespace DirectPay

structure Facts where
  credit : Disallowance
  paymentOnElection : Nat
  allowableWithout38c : Nat
  secretaryDeterminationYear : Nat
  reasonableCauseEstablished : Bool
  deriving Repr, ToJson, FromJson
structure Result where
  increaseYear : Nat
  firstChapterIncreaseCents : Nat
  expressEnergyProvision : Bool
  deriving Repr, DecidableEq, ToJson

def valid (x : Facts) : Bool :=
  salesYear x.credit.taxYearStart && 2025 ≤ x.secretaryDeterminationYear

def missing := "2025 credit tax year and the year in which the Secretary determined any excessive payment"

def result (x : Facts) : Result :=
  ⟨x.secretaryDeterminationYear,
    (x.paymentOnElection-x.allowableWithout38c) * (if x.reasonableCauseEstablished then 100 else 120),
    applies x.credit⟩

def Terms (x : Facts) (z : Result) : Prop :=
  let excess := x.paymentOnElection-x.allowableWithout38c
  z.increaseYear = x.secretaryDeterminationYear ∧
  z.firstChapterIncreaseCents = 100*excess + (if x.reasonableCauseEstablished then 0 else 20*excess) ∧
  (z.expressEnergyProvision ↔ Amended x.credit)

theorem effect (x : Facts) (z : Result) : result x = z ↔ Terms x z := by
  cases z; simp [result,Terms,←amended]; grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true x.reasonableCauseEstablished (result x))

def Law (x : Facts) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination True x.reasonableCauseEstablished (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) Iff.rfl (effect x) y

def regime : Rule := rule Law run agrees ⟨laterYear,120000,23000,2027,true⟩


end DirectPay

end TaxLaw.CheckCorporate.EnergyClaimYears
