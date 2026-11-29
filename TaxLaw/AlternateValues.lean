import TaxLaw.AssistedReturn
import TaxLaw.DomesticDecedent
namespace TaxLaw.Norms
open Lean
open Succession
open California (Date)
def takenOnce : Norms.Rule :=
  ⟨.ifTail,"allowance for such items is in effect given by the alternate valuation provided by this section",.noCapital,"deduction under this chapter of any item",.shallLaw,"be allowed"⟩
def executorElection : Norms.Rule :=
  ⟨.plain,"",.plain,"The election provided for in this section",.shallElection,"be made by the executor on the return of the tax imposed by this chapter"⟩
def outerYear : Norms.Rule :=
  ⟨.ifTail,"such return is filed more than 1 year after the time prescribed by law (including extensions) for filing such return",.noCapital,"election",.may,"be made under this section"⟩
-- Adjacent portions are appraised separately if dates or conditions
-- differ. For §2032(b) charitable/marital deductions remove
-- contingency as well as mere lapse. Keep the sign of the change.
structure ChangeInValue where
  atDeath : Nat
  observedAt : Date
  laterMarket : Nat
  changeFromLapse : Int
  changeFromContingency : Int
  deriving Repr,ToJson,FromJson
def actualChange (v : ChangeInValue) :=
  (v.laterMarket:Int)-v.atDeath-v.changeFromLapse
def valuedLater (charityOrSurvivor : Bool) (v : ChangeInValue) : Int :=
  v.atDeath+actualChange v-(if charityOrSurvivor then v.changeFromContingency else 0)
def appraisal (decedent : Date) (disposed : Option Date)
    (deduction : Bool) (v : ChangeInValue) : Option Nat :=
  if !decedent.valid || disposed.any (fun d => !d.valid || d.stamp < decedent.stamp) ||
      v.observedAt ≠ alternativeDay decedent disposed || valuedLater deduction v < 0
  then none else some (valuedLater deduction v).toNat
theorem six_month_cut (d t : Date) :
    (t.stamp < (later d 6).stamp → alternativeDay d (some t) = t) ∧
    ((later d 6).stamp ≤ t.stamp → alternativeDay d (some t) = later d 6) ∧
    alternativeDay d none = later d 6 := by
  simp [alternativeDay,firstDate];grind
theorem lapse_only (q : ChangeInValue) :
    (valuedLater false q)+q.changeFromLapse=q.laterMarket ∧
    (valuedLater true q)+q.changeFromContingency=valuedLater false q ∧
    ((q.atDeath:Int)+q.changeFromLapse=q.laterMarket → valuedLater false q=q.atDeath) := by
  simp [valuedLater,actualChange];omega
def keepDeduction (already : Bool) (otherwiseAllowed : Nat) :=
  if already then 0 else otherwiseAllowed
theorem duplicate_allowance (a : Bool) (n : Nat) :
    Quoted.interpret (.directive takenOnce) (some true) (conveyed (some a) none) =
       yesEntry .deny a ∧ (a → keepDeduction a n = 0) := by
  exact ⟨sufficient_effect takenOnce .ifTail _ _ (by check_words) rfl (by decide) rfl rfl rfl,
         fun h => by simp [keepDeduction,h]⟩
theorem credited_decrease (due : Date) (submitted : Option Date) (a b : Valuation) (elected : Bool) :
    yes2032 elected due submitted a b ↔ elected ∧
       (∃ t, submitted = some t ∧ t.stamp ≤ (later due 12).stamp) ∧
       b.gross<a.gross ∧ b.creditedCh11Cents+b.creditedCh13Cents<a.creditedCh11Cents+a.creditedCh13Cents := by
  cases submitted <;> simp [yes2032,reducedBoth,and_assoc]
end TaxLaw.Norms
