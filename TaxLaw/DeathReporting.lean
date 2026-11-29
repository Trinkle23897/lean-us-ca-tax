import TaxLaw.GSTFlow
import TaxLaw.DividendHolding
namespace TaxLaw.Succession
open Lean SourceReading
open California (Date)

/-- Civil dates before holiday, disaster or granted-extension adjustments. -/
def later (d : Date) (months : Nat) : Date :=
  let a := ISO.afterMonths d months
  if a.valid then a else
    let b := {a with day := 30}
    if b.valid then b else
      let c := {a with day := 29}
      if c.valid then c else {a with day := 28}
def firstDate (d e : Date) := if d.stamp ≤ e.stamp then d else e
def plusDays (d : Date) : Nat → Date
  | 0 => d
  | n+1 => plusDays (California.Statute.tomorrow d) n

-- The filing measure uses values at death regardless of elections.
structure Filing where
  citizenOrDomiciled : Bool
  coveredGrossAtDeath : Nat
  adjustedTaxableGifts : Nat
  specificExemption : Nat
  deriving Repr, ToJson, FromJson
def reducedThreshold (q : Filing) :=
  (if q.citizenOrDomiciled then Wealth.exclusion else 60000)-q.adjustedTaxableGifts-q.specificExemption
def mandated (q : Filing) := decide (q.coveredGrossAtDeath > reducedThreshold q)
def atDeath : Article "US:6018" :=
  ⟨direct (fun _ : Filing × Bool × Bool => true) (fun (x,missingPart,ownerNotified) =>
     (mandated x,mandated x && missingPart,mandated x && missingPart && ownerNotified))⟩
theorem threshold_zero_floor (x : Filing) (empty : x.coveredGrossAtDeath = 0) :
    mandated x = false := by simp [mandated,empty]
theorem matches_full (e : Wealth.Estate) (pos : e.grossIncludingAdjustments > 0) :
    mandated ⟨true,e.grossIncludingAdjustments,e.adjustedTaxableGifts,0⟩ =
      (Wealth.estateTax e).thresholdExceeded := by
  simp only [mandated,reducedThreshold,Wealth.estateTax,↓reduceIte,Nat.sub_zero]
  congr 1; apply propext; omega

structure Item709 where
  annualOrDirectExcluded : Bool
  maritalDeduction : Bool
  charitableDeduction : Bool
  entireAndNoOtherGiftToNoncharity : Bool
  designatedSpecial : Bool
def requires709 (g : Item709) :=
  !(g.annualOrDirectExcluded || g.maritalDeduction ||
      (g.charitableDeduction && (g.entireAndNoOtherGiftToNoncharity || g.designatedSpecial)))
def atGift : Article "US:6019" :=
  ⟨direct (fun _ : List Item709 => true) (fun x => x.any requires709)⟩

def dueGift (incomeFilingExtensionOrApril15 : Date) (donorYearExtendedEstateDue : Option Date) :=
  firstDate incomeFilingExtensionOrApril15 (donorYearExtendedEstateDue.getD incomeFilingExtensionOrApril15)
def dueEstate (death : Date) := later death 9
def returns : Article "US:6075" :=
  ⟨direct (fun t : Date × Option Date × Option Date × Bool => t.1.valid2025)
    (fun (death,extendedEstate,extendedGift,donorDeath) =>
     let e := extendedEstate.getD (dueEstate death)
     (e,dueGift (extendedGift.getD ⟨2026,4,15⟩) (if donorDeath then some e else none)))⟩
def first8971 (due submitted : Date) := plusDays (firstDate due submitted) 30
def basisReports : Article "US:6035" :=
  ⟨direct (fun q : Bool × Date × Date × Option Date => q.1)
      (fun (_,due,sent,adjustment) =>
          (first8971 due sent,adjustment.map (fun d => plusDays d 30)))⟩
theorem donor_death_limit (a b : Date) :
    (dueGift a (some b)).stamp ≤ a.stamp ∧ (dueGift a (some b)).stamp ≤ b.stamp := by
  simp only [dueGift,firstDate,Option.getD_some]; split <;> omega
theorem month_end_rules : dueEstate ⟨2025,5,31⟩ = ⟨2026,2,28⟩ ∧
    first8971 ⟨2026,1,1⟩ ⟨2025,12,15⟩ = ⟨2026,1,14⟩ := by decide +kernel
end TaxLaw.Succession
