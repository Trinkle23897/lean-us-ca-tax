import TaxLaw.ProtectedUses
namespace TaxLaw.CivicProperty
open SourceReading Procedure Merchants Lean
inductive Result where
 | no | ordinary | discretionary | cancelAndEscapePossible
 deriving Repr,DecidableEq,ToJson
structure Availability where
  publicDaysPriorYear : Nat
  daysFromFirstAvailabilityBeforeLien : Option Nat
  writtenCertificationFirst12Months : Bool
  deriving Repr,ToJson,FromJson
def met (minDays : Nat) (q : Availability) := decide (minDays≤q.publicDaysPriorYear)
def possible (minDays : Nat) (q : Availability) :=
 met minDays q || (q.daysFromFirstAvailabilityBeforeLien.any (· < minDays) &&
                   q.writtenCertificationFirst12Months)
def openRegularly (weeksAtLeast20Hours : Nat) := decide (weeksAtLeast20Hours≥35)
structure Museum where
  eligibleWorkOrAircraftAndClaim : Bool
  loanBySellerPrimarilyHoldingForSale : Bool
  appropriatePubliclyOwnedSite : Bool
  prescribedExemptNonprofitSite : Bool
  weeksAtLeast20HoursInPrevious12Months : Nat
  officerWrittenRegularityPromise : Bool
  display : Availability
  alreadyGrantedAndStatutoryCertificationBreach : Bool
  deriving Repr,ToJson,FromJson
def sufficient (q : Museum) := q.appropriatePubliclyOwnedSite ||
 (q.prescribedExemptNonprofitSite && openRegularly q.weeksAtLeast20HoursInPrevious12Months)
def conditionalSite (q : Museum) := sufficient q ||
 (q.prescribedExemptNonprofitSite && q.officerWrittenRegularityPromise)
def exhibit (q : Museum) : Result :=
 if q.alreadyGrantedAndStatutoryCertificationBreach then .cancelAndEscapePossible
 else if !q.eligibleWorkOrAircraftAndClaim || q.loanBySellerPrimarilyHoldingForSale ||
  !possible 90 q.display || !conditionalSite q then .no
 else if met 90 q.display && sufficient q then .ordinary else .discretionary
theorem promise_not_enough (q : Museum) (h : q.display.publicDaysPriorYear < 90) :
 exhibit q ≠ .ordinary := by
 unfold exhibit; simp [met,Nat.not_le.mpr h]; grind
def historicalAircraft (p : Bool × Bool × Bool × Nat × Nat × Availability × Bool × Bool) :=
 let (individualNotForSale,noCommercialOrGeneralTransport,poweredHistoricalType,typeAge,known,days,
      attendanceAndClaim,initialApplication) := p
 let eligible := individualNotForSale && noCommercialOrGeneralTransport &&
   ((poweredHistoricalType && typeAge≥35) || known<5) && attendanceAndClaim
 (if !eligible || !possible 12 days then Result.no else if met 12 days then .ordinary else .discretionary,
   if initialApplication then 35 else 0)
structure Vessel where
  documented : Bool
  eligibleExclusiveSeaHarvestOrResearch : Bool
  exclusivelyFishingForHireExceptSpecifiedExcursions : Bool
  currentInspection : Bool
  passengersForHire : Nat
  priorLoggedTime : Nat
  excursionTime : Nat
  fullValueCents : Nat
  filingAcceptedFull : Bool
  filingAcceptedUnder275Point5 : Bool
  deriving Repr,ToJson,FromJson
def chartered (v : Vessel) := v.exclusivelyFishingForHireExceptSpecifiedExcursions &&
 v.currentInspection && v.passengersForHire≥7 && v.excursionTime*100 ≤ 15*v.priorLoggedTime
def qualifies (v : Vessel) := v.documented && (v.eligibleExclusiveSeaHarvestOrResearch || chartered v)
def assessedBP (v : Vessel) :=
 if !qualifies v then 10000 else if v.filingAcceptedFull then 400
 else if v.filingAcceptedUnder275Point5 then 10000 - (10000-400)*80/100 else 10000
theorem late_on_reduction (v : Vessel) (h : qualifies v)
    (a : v.filingAcceptedFull=false) (l : v.filingAcceptedUnder275Point5) :
 assessedBP v=2320 := by simp [assessedBP,h,a,l]
structure VesselAssessment where
  useQualifies : Bool
  taxableBP : Nat
  assessedTimes10000Cents : Nat
  deriving Repr,DecidableEq,ToJson
def documented (v : Vessel) : Except String VesselAssessment :=
 if v.excursionTime>v.priorLoggedTime || (v.filingAcceptedFull && v.filingAcceptedUnder275Point5)
 then .error "Inconsistent prior activity or filing."
 else .ok ⟨qualifies v,assessedBP v,assessedBP v*v.fullValueCents⟩
def vesselCase (hours : Nat) (late : Bool) : Vessel :=
 ⟨true,false,true,true,7,1000,hours,10000000,!late,late⟩
structure Admission where
  result : Result
  deriving Repr,DecidableEq,ToJson
def outcome (m : Museum) : Admission := ⟨exhibit m⟩
def loan (days : Nat) (broken : Bool) : Museum :=
 ⟨true,false,false,true,35,false,⟨days,some days,true⟩,broken⟩
def art : Article "CA:217" :=
  ⟨onFacts exhibit⟩
def aerospace : Article "CA:217.1" :=
  ⟨onFacts exhibit⟩
def serviceOnly : Article "CA:220" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (hereOnLienSolelyForMaintenanceOrModification,normallyBasedHere,operatedWithinOrIntoCA) := q
    hereOnLienSolelyForMaintenanceOrModification && !normallyBasedHere && !operatedWithinOrIntoCA)⟩
def individualPlane : Article "CA:220.5" :=
  ⟨onFacts historicalAircraft⟩
def reduced : Article "CA:227" :=
  ⟨onFacts documented⟩
def oneBoat : Article "CA:228" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Bool =>
    let (marketIncludingEquipment,qualifyingNoncommercial,servesBoatOver400,anotherExemptOnLien) := q
    marketIncludingEquipment≤40000 && qualifyingNoncommercial && !servesBoatOver400 && !anotherExemptOnLien)⟩
def floating : Article "CA:229" :=
  ⟨institution "Assess a defined floating home like real property with the 1979 lien date substituted for 1975."⟩
def historicalBoat : Article "CA:230" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Nat × Nat × Nat × Bool =>
    let (historicWooden,qualifiedNonprofitOwnerOperator,noInurement,primaryMuseum,weeks,fundraiserCharter,operating,netDedicated) := q
    historicWooden && qualifiedNonprofitOwnerOperator && noInurement && primaryMuseum &&
      openRegularly weeks && fundraiserCharter*5≤operating*2 && netDedicated)⟩
end TaxLaw.CivicProperty
