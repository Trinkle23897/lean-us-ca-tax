import TaxLaw.FamilyValuation
namespace TaxLaw.Succession
open Lean SourceReading
open California (Date)

-- One parcel, one eligible heir starts qualifying use on death.
-- Isolate §2032A from §2032 and DSUE. Entire sale and no prior
-- transfers. Other years' laws are not predicted in the example.
structure FarmTransfer where
  onlyOneParcelAndHeirNoOtherAdjustments : Bool
  death : Date
  basis : Farm
  other : Nat
  secureEvent : LaterFarm
  dateOfEvent : Date
  deriving Repr, ToJson, FromJson
structure RecaptureBill where
  qualifies : Bool
  estateReduction : Nat
  valueForEstate : Nat
  ordinaryCents : Nat
  dueCents : Nat
  recoveredCents : Nat
  dueAfterEvent : Option Date
  retainedBenefitCents : Nat
  deriving DecidableEq, Repr, ToJson
def noOtherTax (n : Nat) := Wealth.tentativeCents n-Wealth.maxCredit 0
def familyUse (q : FarmTransfer) : Except String RecaptureBill := do
  let f := q.basis
  let s := q.dateOfEvent
  let d := q.death
  let total := q.other+f.grossFMV
  if !q.onlyOneParcelAndHeirNoOtherAdjustments || !d.valid2025 || !s.valid ||
     s.stamp ≤ d.stamp || f.adjustedQualifiedReal > f.allRelevantAdjustedBusiness ||
     f.allRelevantAdjustedBusiness > f.adjustedGross || f.adjustedGross > total ||
     f.adjustedQualifiedReal > f.grossFMV || f.familyOwnershipUseParticipationMonthsOf96 > 96 ||
     (q.secureEvent.inRecapturePeriodBeforeHeirDeath && s.stamp > (later d 120).stamp) then
    throw "Confirm the family business, statutory use appraisal, qualifying agreement, immediate use, a single parcel and disposition, no prior gifts, other credits, GST, timber or later legal change."
  let cut := farmReduction f
  let before := noOtherTax total
  let tax := noOtherTax (total-cut)
  let value := f.grossFMV-cut
  let got := additionalFarm q.secureEvent value (before-tax)
  return ⟨farmEligible f,cut,value,before,tax,got,
          if got > 0 then some (later s 6) else none,before-tax-got⟩
def landToFamily (months := 60) (continueInFamily := false) : FarmTransfer :=
  ⟨true,⟨2025,3,15⟩,⟨true,true,months,18000000,9200000,5000000,5000000,3300000⟩,
    13000000,⟨true,!continueInFamily,false,false,4010000⟩,⟨2025,11,30⟩⟩
theorem reduced_tax (v decrease : Nat) :
    noOtherTax (v-decrease) ≤ noOtherTax v := by
  apply Nat.sub_le_sub_right
  apply Wealth.marginal_nondecreasing
  omega
end TaxLaw.Succession
