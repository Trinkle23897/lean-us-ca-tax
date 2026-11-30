import TaxLaw.AirportAllocationRegimes
import TaxLaw.FractionFleet
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure FleetMovement where
  year : Nat
  caCounty : Option Nat
  makeModelSeries : Nat
  arrival : Bool
  contact : AssetSitus.Contact
  count : Nat
  deriving Repr, ToJson, FromJson
structure FleetManagement where
  aircraft5303 : Bool
  registeredFractionalFAA : Bool
  designated : Option Date
  accepted : Bool
  year : Nat
  previouslyAssessedAnnually : Bool
  assessedForThisPriorYear : Bool
  limitationInapplicableOrWaived : Bool
  county : Nat
  makeModelSeries : Nat
  unallocatedTypeDollars : Nat
  movements : List FleetMovement
  yearsBetweenAudits : Nat
  auditCounties : Nat
  allCaPersonalAndFixtures : Bool
  deriving Repr, ToJson, FromJson
def firstFleetLead (p : FleetManagement) := p.designated.any (fun d => d.valid && d.stamp≤20071001) && p.accepted
def fleetHistory (p : FleetManagement) : AssetSitus.Fleet :=
  let prior := p.movements.filter fun m => m.year+1 == p.year && m.count>0 &&
    (!m.arrival || AssetSitus.qualifies m.contact)
  let contacts := prior.filterMap fun m => if m.arrival && m.caCounty.isSome then some m.contact else none
  let fleetType := prior.filter fun m => m.makeModelSeries == p.makeModelSeries
  let count := fun (ls : List FleetMovement) => (ls.map FleetMovement.count).sum
  let localMoves := fleetType.filter fun m => m.caCounty == some p.county
  let arrivals := count (localMoves.filter FleetMovement.arrival)
  ⟨p.aircraft5303 && p.registeredFractionalFAA,firstFleetLead p,contacts,arrivals,count localMoves-arrivals,
    count fleetType,p.unallocatedTypeDollars⟩
def fleetMovementRows (src : String) (p : FleetManagement) : Plan RegionalEffect :=
  let f := fleetHistory p
  let b := f.fractionalWithFAA
  let lead := b && f.leadAccepted
  let present := f.caSitusContactsComplete.any AssetSitus.qualifies
  let lookback := !p.previouslyAssessedAnnually && !p.assessedForThisPriorYear && p.limitationInapplicableOrWaived
  let included := lead && present && (p.year≥2007 || lookback)
  let allocation := (AssetSitus.fractional f).toOption.bind AssetSitus.Assessment.onManager
  let share := allocation.getD ⟨0,1,0⟩
  let compute := included && allocation.isSome
  let factor := (share.numerator : Rat)/share.denominator
  let allocate := exactPercent compute (100*factor) ++ measured compute (100*factor*p.unallocatedTypeDollars) ++
    seek (included && !compute) "Verify worldwide movements by fleet type."
  let duty := regionalRow lead
  match src with
  | "1160" => ⟨src,[parcelTest b,regionalRow true "Fractional program definitions.",parcelTest p.aircraft5303,
      regionalRow b "Combine all aircraft operated by one program manager.",regionalRow b "Classify by make, model and series.",
      parcelTest p.registeredFractionalFAA,regionalRow (b && present) "Qualifying California landing.",
      regionalRow included "Distribute under section 5451 et seq.",parcelTest lead]⟩
  | "1161" => ⟨src,[regionalRow included "Assess fleet to controlling manager and notify manager.",
      parcelTest (included && p.previouslyAssessedAnnually),parcelTest (included && !p.previouslyAssessedAnnually),
      regionalRow (b && present) "California fleet situs established.",allocate]⟩
  | _ => ⟨src,[dueOn b ⟨2007,10,1⟩,duty "Accepted lead county designation.",
      duty "Notify assigned manager in writing." ++ deadlineOptionRow lead (p.designated.map (fun d => firstAfterDesignation d 10)),
      duty "Receive 441(l) statement.",duty "Calculate whole values under 5363 and 5364.",
      duty "Electronically transmit values and 1161 factors to each affected county.",duty "Lead centralized audit.",
      regionalRow included "Local assessor solely responsible for assessment and enrollment. May consult lead." ++ allocate,
      duty "Apply Rule 322 and sections 408, 451, 1606.",
      duty "Central audit optional every four years by one to three subcommittee-selected counties." ++
        regionalRow (lead && AssetSitus.localAudit p.yearsBetweenAudits p.auditCounties && p.allCaPersonalAndFixtures)
          "Satisfies each county's section 469 audit."]⟩
def managedFleet : FleetManagement :=
  ⟨true,true,some ⟨2007,10,1⟩,true,2025,true,false,false,2,1,12000000,
    [⟨2024,some 2,1,true,⟨true,true⟩,1⟩,⟨2024,some 2,1,false,⟨true,false⟩,1⟩,
     ⟨2024,some 5,2,true,⟨true,false⟩,1⟩,⟨2024,none,1,true,⟨true,false⟩,249⟩,
     ⟨2024,none,1,false,⟨true,false⟩,249⟩],4,2,true⟩
theorem county_type_and_fleet_situs :
    (fleetHistory managedFleet).checkedPriorYearTypeLocalArrivals = 0 ∧
    (fleetHistory managedFleet).typeWorldwideMovements = 499 ∧
    (fleetHistory managedFleet).caSitusContactsComplete.any AssetSitus.qualifies = true := by decide
end TaxLaw.StateProcedureLaw
