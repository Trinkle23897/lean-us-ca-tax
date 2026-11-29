import TaxLaw.DeniedNotice
namespace TaxLaw.LiteralLaw
open Lean
inductive LevySet where
  | ownPart | dueTaxes | payableTaxes | sales | timber | surcharge
  | fees (plural : Bool) | motor | useFuel | diesel
  deriving Repr,DecidableEq,ToJson,FromJson
def LevySet.payable : LevySet → Bool
  | .payableTaxes | .sales | .timber | .surcharge => true | _ => false
def LevySet.what : LevySet → String
  | .payableTaxes | .motor | .dueTaxes => "taxes"
  | .fees p => if p then "fees" else "fee"
  | .sales => "sales or use tax or amount of use tax"
  | .timber => "timber yield tax or timber reserve fund tax"
  | .surcharge => "surcharge"
  | _ => "amounts"
def LevySet.parts : LevySet → String
  | .ownPart => " under this part"
  | .motor => " under this part, Part 3 (commencing with Section 8601), and Part 31 (commencing with Section 60001)"
  | .useFuel => " under this part, Part 2 (commencing with Section 7301), and Part 31 (commencing with Section 60001)"
  | .diesel => " under this part, Part 2 (commencing with Section 7301), and Part 3 (commencing with Section 8601)"
  | _ => ""
def LevySet.text (w : LevySet) := [
  "If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any " ++
  w.what ++ " due" ++ (if w.payable then " and payable" else "") ++ " from the plaintiff" ++ w.parts ++
  (if w.payable then ". The balance of the judgment" else if w.parts.isEmpty then ", and the balance"
   else ", and the balance of the judgment") ++ " shall be refunded to the plaintiff."]

inductive Charge where
  | salesTax | useTax | useAmount | timberYield | timberReserve | otherTax | fee | surcharge | other
  deriving DecidableEq,Repr,ToJson,FromJson
def Charge.tax : Charge → Bool
  | .salesTax | .useTax | .timberYield | .timberReserve | .otherTax => true
  | _ => false
structure Arrear where
  kind : Charge
  partOfDivision2 : Nat
  plaintiffOwesNow : Bool
  payable : Bool
  cents : Nat
  deriving Repr,ToJson,FromJson
def levyMatches (w : LevySet) (here : Nat) (q : Arrear) : Bool :=
  let vehicle := [2,3,31].contains q.partOfDivision2
  match w with
  | .ownPart => here == q.partOfDivision2
  | .motor => vehicle && q.kind.tax
  | .useFuel | .diesel => vehicle
  | .dueTaxes | .payableTaxes => q.kind.tax
  | .fees .. => q.kind == .fee
  | .sales => [Charge.salesTax, .useTax, .useAmount].contains q.kind
  | .timber => [Charge.timberYield,.timberReserve].contains q.kind
  | .surcharge => q.kind == .surcharge
def applicableDebt (w : LevySet) (here : Nat) (q : Arrear) :=
  q.plaintiffOwesNow && (!w.payable || q.payable) && levyMatches w here q
theorem debtor_sales (q : Arrear) (part : Nat) :
    applicableDebt .sales part q ↔ q.plaintiffOwesNow ∧ q.payable ∧
       (q.kind = .salesTax ∨ q.kind = .useTax ∨ q.kind = .useAmount) := by
  simp [applicableDebt,LevySet.payable,levyMatches,and_assoc]

structure Judgment where
  awardedToPlaintiff : Bool
  judgmentCents : Nat
  part : Nat
  obligations : List Arrear
  deriving Repr,ToJson,FromJson
def owed (w : LevySet) (x : Judgment) :=
   ((x.obligations.filter (applicableDebt w x.part)).map Arrear.cents).sum
inductive Payment where
  | noAward
  | allocated (creditCents refundedCents remainingDebtCents : Nat)
  deriving Repr,DecidableEq,ToJson
def allocate (w : LevySet) (x : Judgment) : Payment :=
  let o := owed w x
  if x.awardedToPlaintiff then .allocated (min x.judgmentCents o) (x.judgmentCents-o) (o-x.judgmentCents)
  else .noAward
-- Conservation and priority characterize the legal effect uniquely.
def PaidOut (w : LevySet) (x : Judgment) : Payment → Prop
  | .noAward => ¬x.awardedToPlaintiff
  | .allocated a b c => x.awardedToPlaintiff ∧ a+b = x.judgmentCents ∧
      a+c = owed w x ∧ (b = 0 ∨ c = 0)
theorem allocates_first (w : LevySet) (x : Judgment) (p : Payment) :
    allocate w x = p ↔ PaidOut w x p := by
  cases p <;> cases h : x.awardedToPlaintiff <;> simp [allocate,PaidOut,h];omega
theorem excluded_balance (w : LevySet) (x : Judgment) (q : Arrear)
    (drop : ¬applicableDebt w x.part q) :
    allocate w {x with obligations:=q::x.obligations} = allocate w x := by
  simp [allocate,owed,drop]
def creditReading (w : LevySet) : Reading Judgment Payment :=
  ⟨w.text,fun x => some (allocate w x),PaidOut w,by simp [allocates_first]⟩
end TaxLaw.LiteralLaw
