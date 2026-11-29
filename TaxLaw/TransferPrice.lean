import TaxLaw.PassedHomeReturn
namespace TaxLaw.RealLaw
open Lean
open California (Date)
open Realty (Move Award)
-- One claimant and one entire residential unit. Full cash and taxable
-- values already incorporate the adjustments between the two dates.
def percentage (x : Move) :=
  if x.acquired.stamp < x.sold.stamp then 100 else if ISO.within x.sold 12 x.acquired then 105 else 110
def transferBasisCents (x : Move) :=
  100*x.originalAdjustedBase + (100*x.replacementFullCash - percentage x*x.originalAdjustedFullCash)
def eligibleAgeOrLoss (x : Move) : Prop :=
  ((55 ≤ x.ageAtSale ∨ x.severelyPermanentlyDisabled) ∧ x.priorAgeOrDisabilityTransfers < 3) ∨
  ∃ d, x.disaster = some d ∧ d.eligibleEmergency ∧
      (2*d.landLoss > d.previousLand ∨ 2*d.buildingLoss > d.previousBuilding)
def eligibleUnit (x : Move) : Prop :=
  eligibleAgeOrLoss x ∧ x.saleForConsideration ∧ x.saleReassessableAtFullCash ∧ x.bothInCalifornia ∧
    x.occupiesEligibleReplacementAtFiling ∧ (ISO.within x.sold 24 x.acquired ∨ ISO.within x.acquired 24 x.sold) ∧
    (x.originalOwnedOccupiedExemptOn = x.sold ∨ Realty.inWindow x.originalOwnedOccupiedExemptOn x.acquired)
theorem age_damage_and_time (x : Move) : Realty.moveEligible x = true ↔ eligibleUnit x := by
  have c : Realty.claimant x = true ↔ eligibleAgeOrLoss x := by
    unfold Realty.claimant eligibleAgeOrLoss
    cases x.disaster <;> simp [Realty.victim,or_comm]
  simp [Realty.moveEligible,eligibleUnit,c,Realty.inWindow];grind
def laterDate (x : Move) := if x.sold.stamp > x.acquired.stamp then x.sold else x.acquired
def datesOK (x : Move) :=
  (laterDate x).valid2025 && x.sold != x.acquired &&
  [x.acquired,x.sold,x.filed,x.originalOwnedOccupiedExemptOn].all
     (fun d => d.valid && !(d.month == 2 && d.day == 29)) &&
  x.filed.stamp ≥ (laterDate x).stamp && x.originalOwnedOccupiedExemptOn.stamp ≤ x.sold.stamp &&
  x.disaster.all (fun d => d.landLoss ≤ d.previousLand && d.buildingLoss ≤ d.previousBuilding)
structure TransferCost where
  relief : Award
  event : Date
  eventBaseCents : Nat
  laterUnfactoredCents : Option Nat
  deriving Repr,DecidableEq,ToJson
def reset (x : Move) : TransferCost := ⟨.unavailable,laterDate x,100*x.replacementFullCash,none⟩
def takeOver (x : Move) (onTime : Bool) : TransferCost :=
  if onTime then ⟨.retroactive,laterDate x,transferBasisCents x,none⟩ else
   ⟨.prospective x.filed.year,laterDate x,100*x.replacementFullCash,some (transferBasisCents x)⟩
-- §69.6(d)(13) and Rule 462.540(c)(2) express before and following
-- dates. With one common date this reading requests further review.
def transferred (x : Move) : Option TransferCost :=
  if !datesOK x then none else
  if Realty.moveEligible x then some (takeOver x (ISO.within x.acquired 36 x.filed)) else some (reset x)
theorem amount_after_move (x : Move) (v : TransferCost) :
    transferred x = some v ↔ datesOK x ∧
      ((¬eligibleUnit x ∧ v = reset x) ∨
       (eligibleUnit x ∧ v = takeOver x (ISO.within x.acquired 36 x.filed))) := by
  simp only [transferred,←age_damage_and_time]
  cases datesOK x <;> cases Realty.moveEligible x <;> simp [eq_comm]
theorem adjusted_difference (x : Move) (v : TransferCost) (ok : transferred x = some v)
    (retro : v.relief = .retroactive) :
    let old := percentage x*x.originalAdjustedFullCash
    let newPrice := 100*x.replacementFullCash
    v.eventBaseCents + min newPrice old = 100*x.originalAdjustedBase + newPrice ∧
    v.event.stamp = max x.sold.stamp x.acquired.stamp := by
  rcases ((amount_after_move x v).mp ok).2 with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · simp [reset] at retro
  · unfold takeOver at *
    split at retro <;> simp_all [transferBasisCents,laterDate]
    split <;> omega
def boeMove (age : Nat) : Move :=
  ⟨⟨2025,4,1⟩,⟨2025,8,1⟩,⟨2025,10,7⟩,true,true,true,⟨2025,4,1⟩,true,
    age,false,none,0,300000,550000,600000⟩
-- Use the prices in BOE Rule 462.540(b)(2) and shift both dates to 2025.
theorem price_check :
    (transferred (boeMove 55)).map (·.eventBaseCents) = some 32250000 ∧
    (transferred (boeMove 54)).map (·.eventBaseCents) = some 60000000 ∧
    (Realty.replace (boeMove 55)).toOption.map (·.onEvent) = some 322500 :=
  by decide +kernel
end TaxLaw.RealLaw
