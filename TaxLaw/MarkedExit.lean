import TaxLaw.Expatriation
namespace TaxLaw.International
open Lean SourceReading

-- Notice 2009-85, §3. Exact fractions, before separate deduction
-- limitations on losses, so an asset with a loss absorbs no exclusion.
structure GainLot where
  basisNow : Nat
  residentFloorAdjustment : Nat
  optedOutIrrevocably : Bool
  exitFMV : Nat
  longCapital : Bool
  deriving Repr, ToJson, FromJson
def exitBasis (q : GainLot) :=
  q.basisNow + (if q.optedOutIrrevocably then 0 else q.residentFloorAdjustment)
def changeAtExit (q : GainLot) : Int := (q.exitFMV:Int)-exitBasis q
def appreciated (q : GainLot) := (changeAtExit q).toNat
structure Deemed where
  basisExitOnly : Nat
  laterAdjustment : Int
  numeratorExcluded : Nat
  numeratorForReturn : Int
  denominator : Nat
  isLong : Bool
  deriving DecidableEq, Repr, ToJson
def exitSlice (a : GainLot) (gross : Nat) : Deemed :=
  let base := max 1 gross
  let portion := min gross 890000 * appreciated a
  ⟨exitBasis a,changeAtExit a,portion,changeAtExit a*base-portion,base,a.longCapital⟩
def gainTotal (rows : List GainLot) := (rows.map appreciated).sum
def marked (rows : List GainLot) :=
  let gross := gainTotal rows
  rows.map (fun x => exitSlice x gross)
theorem allocate_exclusion (xs : List GainLot) :
    ((marked xs).map Deemed.numeratorExcluded).sum =
        min (gainTotal xs) 890000 * gainTotal xs := by
  have total (n : Nat) (ws : List GainLot) :
      ((ws.map (fun x => exitSlice x n)).map Deemed.numeratorExcluded).sum =
          min n 890000 * (ws.map appreciated).sum := by
    induction ws with
    | nil => simp
    | cons a rest ih =>
        simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
        rfl
  exact total (gainTotal xs) xs
theorem no_loss_disappears (a : GainLot) (t : Nat) (h : a.exitFMV ≤ exitBasis a) :
    (exitSlice a t).numeratorExcluded = 0 ∧
    (exitSlice a t).numeratorForReturn = changeAtExit a * (exitSlice a t).denominator := by
  have p : appreciated a = 0 := by unfold appreciated changeAtExit; omega
  simp [exitSlice,p]

-- Valid §877A(b) election for one item. Additional chapter 1
-- tax and the recognized gain ratio are separately determined.
structure Delayed where
  approvedSecurityAndIrrevocableWaiver : Bool
  irrevocablySpecifiedLot : Bool
  netAddedTaxChapterOne : Nat
  ratioOfRecognizedGain : Markets.Fraction
  originalReturnDue : Nat
  dispositionReturnDue : Option Nat
  deathReturnDue : Option Nat
  securityFailsAfterAllowedCure : Option Nat
def pendingTax (v : Delayed) : Option (Nat × Nat × Option Nat) := do
  if !v.approvedSecurityAndIrrevocableWaiver || !v.irrevocablySpecifiedLot ||
       !v.ratioOfRecognizedGain.valid then none
  else
    let events := v.dispositionReturnDue.toList++v.deathReturnDue.toList++v.securityFailsAfterAllowedCure.toList
    let last := match events with
      | [] => none
      | d::ds => some (ds.foldl min d)
    return (weight v.netAddedTaxChapterOne v.ratioOfRecognizedGain,v.originalReturnDue,last)

structure DeferredAtExit where
  eligiblePayor : Bool
  informed : Bool
  waiver : Bool
  specialUnvestedRights : Bool
  presentValueOrVestingInclusion : Nat
  laterTaxablePayment : Nat
  deriving Repr, ToJson, FromJson
def eligibleLater (d : DeferredAtExit) := d.eligiblePayor && d.informed && d.waiver
-- Amounts net of non-US services as a nonresident. Subsequent
-- residence does not reverse an earlier deemed distribution.
def exitCompensation (coveredLater : Bool) (d : DeferredAtExit) :=
  if eligibleLater d then (false,0,if coveredLater then 30*d.laterTaxablePayment else 0)
  else (d.specialUnvestedRights,d.presentValueOrVestingInclusion,0)
structure TrustPaid where
  nongrantorBeneficiaryOnPriorDay : Bool
  amountTaxableToUSOwner : Nat
  valueOfProperty : Nat
  trustBasis : Nat
  deriving Repr, ToJson, FromJson
def trustAtExit (coveredLater : Bool) (t : TrustPaid) :=
  if coveredLater && t.nongrantorBeneficiaryOnPriorDay then
    (30*t.amountTaxableToUSOwner,t.valueOfProperty-t.trustBasis)
  else (0,0)
theorem temporary_return (x : DeferredAtExit) (q : TrustPaid) :
    (exitCompensation false x).2.2 = 0 ∧ trustAtExit false q = (0,0) := by
  simp [exitCompensation,trustAtExit]; split <;> rfl
end TaxLaw.International
