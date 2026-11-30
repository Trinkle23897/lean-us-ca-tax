import TaxLaw.FederalRateYears
import TaxLaw.CertifiedFacilities
import TaxLaw.StateRecoveryAdjustments

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ExpenseLaw (Treatment Point168)

-- The start month is either the following month or the first month
-- of the succeeding taxable year. The caller supplies the fiscal year.
structure AirAndWater where
  plant : Treatment
  buildInsteadOfPurchase : Bool
  nextTaxYear : Option California.Date
  month : California.Date
  writtenTermination : Option (California.Date × California.Date)
  recoveredThroughOperationExcludedFromCost : Nat
  additionsAfterStart : Nat
  lifeTenant : Bool
  disposed : Bool
  deriving Repr, ToJson, FromJson

def firstMonth169 (q : AirAndWater) : California.Date :=
  let d := q.plant.finishedOrAcquired
  q.nextTaxYear.getD (ISO.afterMonths {d with day := 1} 1)

def stopped169 (q : AirAndWater) :=
  q.writtenTermination.any fun (notice,stop) =>
    notice.valid && stop.valid && stop.day==1 && notice.stamp < stop.stamp &&
      stop.stamp ≥ (firstMonth169 q).stamp && stop.stamp ≤ q.month.stamp

def installment169 (ca : Bool) (q : AirAndWater) : Option (Nat × Nat) :=
  if stopped169 q || q.disposed then none else
    let t := q.plant
    let first := firstMonth169 q
    (ExpenseLaw.pollution ca t).bind fun s =>
      if q.month.valid && first.valid && first.day==1 && t.finishedOrAcquired.stamp<first.stamp &&
          first.stamp ≤ q.month.stamp && q.month.stamp < (ISO.afterMonths first s.1).stamp then
        -- Constant basis without intervening adjustments. Additions stay outside.
        let useful := t.initialUsefulMonths
        some (t.eligibleCostExcludingAdditions * min 180 useful, useful*s.1)
      else none

theorem additions_do_not_restart (ca : Bool) (q : AirAndWater) (n : Nat) :
    installment169 ca {q with additionsAfterStart := n} = installment169 ca q := rfl

theorem no_amortization_after_notice (ca : Bool) (q : AirAndWater) (stop : stopped169 q) :
    installment169 ca q = none := by
  simp [installment169, stop]

def environmentalRule (q : AirAndWater) : List EstimateLine :=
  let s := q.plant
  let allowed := ExpenseLaw.pollution false s
  let ok := allowed.isSome
  let charge := installment169 false q
  let x := charge.getD (0,1)
  let modified := s.controlsAirRatherThanWater && s.coalFired && s.facilityInService.stamp > 20050411
  let newTerm := modified && s.plantOperationYear ≥ 1976
  let newUse := ExpenseLaw.dates169 s && s.builtOrAcquiredWithNewUse
  let certified := s.stateCertificate.isSome && s.stateAgencyHasJurisdiction
  let same := !s.significantlyChangesOutputLifeCostOrProcess
  let principal := s.eligibleCostExcludingAdditions
  let u := s.initialUsefulMonths
  let cost := principal * min 180 u
  [[clause charge.isSome False (.fractionalDollars x.1 x.2)] ++ quarterDate ok (firstMonth169 q),
   taxLine s.properElection "Prescribed election specifies first month",
   taxLine (ok && stopped169 q) "Resume §167 permanently from termination month",
   taxLine ok "Apply treatment facility definitions",numbers ok (allowed.getD (0,0)).1,
   taxLine certified "State certification within jurisdiction",
   taxLine s.federalApproval "Federal compliance certified to Secretary",
   taxLine same "No significant prohibited effect",
   taxLine same "Screen output, capacity, life and operating costs",
   taxLine same "Screen nature of production process and facility",
   taxLine certified "Air or water authority, including authorized interstate substitute",
   taxLine s.federalApproval (if s.controlsAirRatherThanWater then "HHS" else "Interior"),
   taxLine (newUse && s.identifiableTangibleDepreciableTreatment && !s.mixedBuildingOrComponents)
     "Qualifying depreciable treatment property",
   quarterDate (newUse && q.buildInsteadOfPurchase) s.finishedOrAcquired,
   quarterDate (newUse && !q.buildInsteadOfPurchase) s.finishedOrAcquired,
   baseLine (newUse && q.buildInsteadOfPurchase) principal,
   quarterDate newTerm ⟨2005,4,11⟩,
   taxLine modified "Primarily coal fired, atmospheric control",
   taxLine modified "Remove pre-1976 operation requirement",numbers newTerm 84,
   baseLine true q.recoveredThroughOperationExcludedFromCost,
   [clause ok False (.fractionalDollars cost u)],
   [clause (ok && u>180) False (.rate 180 u)],
   baseLine ok q.additionsAfterStart,
   [clause ok False (.fractionalDollars (principal*u-cost) u)] ++ taxLine ok "Nonamortizable basis may depreciate",
   taxLine true "Former subsection (h) repealed",
   taxLine (ok && q.lifeTenant) "Deduction to life tenant as absolute owner",
   taxLine q.disposed "Test section 1245 recapture"]

def localAcceleratedYears (q : Point168 × Machine.Vines × Treatment) : List EstimateLine :=
  let p := q.1
  let r := ExpenseLaw.substitute168 p
  let claim := ExpenseLaw.replacement false q.2.1
  let s := q.2.2
  let stateMethod := ExpenseLaw.pollution true s
  let point := fun (path : List String) =>
    taxLine (r==some .disapply && path.isPrefixOf p.path) "Omit this MACRS provision"
  [taxLine r.isSome "Modify section 168",
   taxLine (r==some .netTax17039) "Use net tax under 17039",
   point ["b","3","G"],numbers claim.isSome 5,numbers claim.isSome 10,
   taxLine claim.isSome "Obtain and retain prescribed restoration certificate" ++
      missingEstimate (claim.any fun c => !c.certificateObtained) "Missing independent written certification",
   point ["e","3","B","vii"],point ["e","3","B","viii"],point ["e","3","E","vii"],point ["e","6"],
   taxLine (r.isSome && ["g"].isPrefixOf p.path) "Alternative system modified",
   point ["g","1","F"],point ["g","1","G"],taxLine (r==some .reject13204a) "Disregard 13204(a) amendment",
   point ["g","8"],quarterDate (r==some .termination2007) ⟨2007,12,31⟩,
   point ["j"],point ["k"],point ["l"],point ["m"],
   numbers stateMethod.isSome (stateMethod.getD (0,0)).1 ++ baseLine stateMethod.isSome (stateMethod.getD (0,0)).2,
   baseLine (!s.inCalifornia) 0,
   taxLine (s.stateCertificate == some (ExpenseLaw.localBoard s))
    (if s.controlsAirRatherThanWater then "Air Resources Board" else "Water Resources Control Board")]

def forecastSections (k : Machine.ForecastSection) : List EstimateLine :=
  let r := ExpenseLaw.forecast false k
  let tag := match k with
    | .distribution => 1 | .participations => 2 | .geological => 3 | _ => 0
  let omitted := fun (n : Nat) => taxLine (r==some .disapply && tag==n) "Disregard this provision"
  [taxLine (tag != 3) "Modify income forecast method",taxLine (r==some .interest19521) "Section 19521 interest",
   taxLine (r==some .procedureExcept19136) "Part 10.2 except 19136",omitted 1,omitted 2,omitted 3]

def airPlantMonth (d : Nat) : AirAndWater :=
  ⟨ExpenseLaw.plantIn true,true,none,⟨2026,1,1⟩,some (⟨2025,12,31⟩,⟨2026,d,1⟩),0,25000,false,false⟩

theorem airPlant_month_switch :
    installment169 true (airPlantMonth 1) = none ∧
    installment169 true (airPlantMonth 2) = some (15120000,30240) ∧
    installment169 true {(airPlantMonth 2) with plant := ExpenseLaw.plantIn false} = none :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
