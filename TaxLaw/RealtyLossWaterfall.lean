import TaxLaw.PassiveLossAndAllowance
import TaxLaw.PassiveReturn

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Passive
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

abbrev RentalLossInput := Passive.RentInput

/-- The same RentInput checks as the personal tax calculation. Compute the
    regular-tax loss ledgers even if the admitted loss itself exceeds wages.
    Federal excess forms a §172 carry. California excess stays under §17560.5. -/
structure LossByStage where
  insufficientBasis : Nat
  insufficientRisk : Nat
  heldPassive : Nat
  afterBusinessLimit : Loss.BusinessUse
  deriving Repr, ToJson, DecidableEq

def lossesByStage (x : RentInput) (ca : Bool) : LossByStage :=
  let y := annual x ca false
  ⟨(y.rows.map (fun p => p.admitted.basisSuspended)).sum,
   (y.rows.map (fun p => p.admitted.riskSuspended)).sum,
   y.worksheet.result.passiveOnlySuspended,
   Loss.resolve ca x.joint y.ordinary 0⟩

structure SplitRealtyLoss where
  federal : LossByStage
  california : LossByStage
  changeInDeductibleIncome : Int
  deriving Repr, ToJson, DecidableEq

def splitRentalLoss (x : RentInput) : Option SplitRealtyLoss := do
  guard (Passive.verified x)
  let f := lossesByStage x false
  let c := lossesByStage x true
  return ⟨f,c,c.afterBusinessLimit.adjustedIncome - f.afterBusinessLimit.adjustedIncome⟩

def rentalLossLawsRule (k : String) (x : RentInput) : Option (Resolution SplitRealtyLoss) :=
  if ["US:461","US:465","US:469","17561"].contains k then
    (splitRentalLoss x).map (fun p => .onlyWhen true p p)
  else none

theorem rentalLossLaws_cases (k : String) (q : RentInput) (r : SplitRealtyLoss) :
    resolve (rentalLossLawsRule k) q = some r ↔ permits (rentalLossLawsRule k) q r :=
  prescribed_effect _ _ _

def leveragedRentalLoss (minutes : Nat) : RentInput :=
  let year := {normal (-1000000) with basisRoom := some 900000, moneyAndAdjustedPropertyNetAtStart := 700000}
  { Passive.sample minutes with places := [samplePlace year] }

def leveragedShortStay : RentInput :=
  let rental := leveragedRentalLoss 45001
  { rental with places := rental.places.map (fun p => {p with customerUse := rent 6}) }

set_option maxRecDepth 8000 in
theorem professional_renter_one_minute_above_federal_threshold :
    splitRentalLoss (leveragedRentalLoss 45001) =
      some ⟨⟨100000,200000,0,⟨74000,0,-626000,0,74000⟩⟩,
            ⟨100000,200000,700000,⟨0,0,0,0,0⟩⟩,626000⟩ ∧
    (splitRentalLoss (leveragedRentalLoss 45000)).map (·.changeInDeductibleIncome) = some 0 := by decide +kernel

set_option maxRecDepth 8000 in
theorem short_stays_reach_both_limits_but_carry_different_categories :
    (splitRentalLoss leveragedShortStay).map (fun p =>
      (p.federal.afterBusinessLimit.leavesAsNOL,p.california.afterBusinessLimit.leavesAsExcess,
       p.california.afterBusinessLimit.leavesAsNOL)) = some (74000,74000,0) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
