import TaxLaw.ExemptUseOfAsset

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

inductive ForeignUseException where
  | absent | registeredUSFlight | carrierRollingStock | usRollingStock
  | documentedCommerceVessel | crossBorderUSVehicle | crossBorderUSContainer
  | usShelfResources | possessionException | usCommunicationsSatellite
  | domesticTelephoneLink | usOceanResources | usOceanEnergy | usLaunch
  deriving Repr, BEq, ToJson, FromJson

inductive RateUtility where
  | none | electricWaterSewer | localGasSteam | telephoneOrAuthorizedSatellite | pipeline
  deriving Repr, BEq, ToJson, FromJson

structure RecoveryElection where
  asset : RecoveryAsset
  tenant : Lease168 := {}
  tangibleAllowable167 : Bool := true
  excludeElected : Bool := false
  nonYearMethodInFirstYear : Bool := false
  utility : RateUtility := .none
  approvedRates : Bool := false
  sameDepreciationMethod : Bool := true
  periodForTaxBooks : Nat := 0
  periodForCost : Nat := 0
  inconsistentProjectionOrPractice : Bool := false
  reserveAdjustedOrNoDifference : Bool := true
  actualPre86Disqualification : Bool := false
  shiftedPre86Test : Bool := false
  post86AppliedToTransferor : Bool := false
  firstYearOldDeduction : Nat := 0
  firstYearHalfYearDeduction : Nat := 0
  outsideUSPredominantly : Bool := false
  foreignCategory : ForeignUseException := .absent
  maximumLeaseMonthsIn24 : Nat := 0
  northWestWatersExcludingSouthAmerica : Bool := false
  availableExemptProceeds : Nat := 0
  earlierPlacedCosts : Nat := 0
  qualifiedResidential142 : Bool := false
  tradeRestrictions : Bool := false
  discriminatoryActs : Bool := false
  coveredByOrderAndDates : Bool := false
  completedOutsideUS : Bool := false
  basisUSValueBPIncludingPossessions : Nat := 10000
  electADS : Bool := false
  realBusinessElection : Bool := false
  farmingElection : Bool := false
  required280F : Bool := false
  electStraight : Bool := false
  elect150 : Bool := false
  financingActReservation : Bool := false
  welfareActReservation : Bool := false
  oklahomaQualifyingFormerReservation : Bool := false
  predominantActiveOnReservation : Bool := false
  realRentalOnReservation : Bool := false
  regularOffReservationUse : Bool := false
  tribalInfrastructure : Bool := false
  availableToPublic : Bool := false
  connectsWithQualifyingInside : Bool := false
  gaming : Bool := false
  related465Seller : Bool := false
  optOut168j : Bool := false
  deriving Repr, ToJson, FromJson

namespace RecoveryElection
def real (r : RecoveryElection) := r.asset.gds==330 || r.asset.gds==468

def priceRegulated (r : RecoveryElection) := r.approvedRates && r.utility != .none

def normal (r : RecoveryElection) :=
  r.sameDepreciationMethod && r.periodForTaxBooks≥r.periodForCost &&
  r.reserveAdjustedOrNoDifference && !r.inconsistentProjectionOrPractice

def oldException (r : RecoveryElection) :=
  r.real || r.post86AppliedToTransferor || r.firstYearOldDeduction>r.firstYearHalfYearDeduction

def oldRegime (r : RecoveryElection) :=
  r.actualPre86Disqualification || (r.shiftedPre86Test && !r.oldException)

def applies (r : RecoveryElection) :=
  r.asset.placed.valid && r.tangibleAllowable167 && !(r.excludeElected && r.nonYearMethodInFirstYear) &&
  !(r.priceRegulated && !r.normal) && r.asset.kind != .film && r.asset.kind != .recordedSound &&
  !r.oldRegime

def international (r : RecoveryElection) :=
  r.outsideUSPredominantly && (r.foreignCategory== .absent ||
   (r.foreignCategory== .usRollingStock && r.maximumLeaseMonthsIn24>12) ||
   (r.foreignCategory== .usOceanResources && !r.northWestWatersExcludingSouthAmerica))

def importedAsset (r : RecoveryElection) :=
  r.completedOutsideUS || r.basisUSValueBPIncludingPossessions<5000

def part103 (r : RecoveryElection) (cost : Nat) :=
  if r.qualifiedResidential142 then 0 else min cost (r.availableExemptProceeds-r.earlierPlacedCosts)

def requiredReal (r : RecoveryElection) := r.realBusinessElection && (r.real || r.asset.qip)
def requiredFarm (r : RecoveryElection) := r.farmingElection && r.asset.gds≥120

def required (r : RecoveryElection) (financed : Bool) :=
  financed || r.international || (r.coveredByOrderAndDates && r.importedAsset) ||
  r.tenant.exemptUse r.asset || r.requiredReal || r.requiredFarm || r.required280F

def alternative (r : RecoveryElection) (financed : Bool) := r.required financed || r.electADS

def reservation (r : RecoveryElection) :=
  r.financingActReservation || r.welfareActReservation || r.oklahomaQualifyingFormerReservation

def activeOnSite (r : RecoveryElection) := r.predominantActiveOnReservation || r.realRentalOnReservation

def outsideLink (r : RecoveryElection) :=
  r.tribalInfrastructure && r.availableToPublic && r.activeOnSite && r.connectsWithQualifyingInside

def reservationMonths (m : Nat) : Nat :=
  match m with
  | 36 => 24 | 60 => 36 | 84 => 48 | 120 => 72 | 180 => 108 | 240 => 144 | 468 => 264
  | _ => 0

def tribalAsset (r : RecoveryElection) (f : Bool) :=
  r.reservation && r.asset.placed.year≤2021 && !r.required f && r.activeOnSite &&
   (!r.regularOffReservationUse || r.outsideLink) && !r.gaming && !r.related465Seller &&
   reservationMonths r.asset.gds>0

-- Quarter-month units keep both 125% lease floors and all conventions exact.
def period (r : RecoveryElection) (financed : Bool) : Nat :=
  if r.alternative financed then
    max (4*r.asset.ads)
      (if r.tenant.exemptUse r.asset && r.tenant.useGranted then 5*r.tenant.months r.real else 0)
  else if r.tribalAsset financed && !r.optOut168j then 4*reservationMonths r.asset.gds
  else 4*r.asset.gds

def systemLines (r : RecoveryElection) (cost : Nat) : List EstimateLine :=
  let x := r.asset
  let t := metTest
  let no := r.tangibleAllowable167 && !r.applies
  let financed := r.part103 cost
  let f := financed>0
  let alternative := r.applies && r.alternative f
  let te := r.tenant.exemptUse x
  let alternativeLife := rateAtRow alternative (r.period f) 4
  let exception := r.outsideUSPredominantly && !r.international
  let foreign := fun v => t (exception && r.foreignCategory==v)
  let execOrder := r.coveredByOrderAndDates && r.importedAsset
  let bond := baseLine f financed
  [taxLine no "Excluded from MACRS.",t (r.excludeElected && r.nonYearMethodInFirstYear),
   t r.excludeElected,t r.nonYearMethodInFirstYear,t (r.priceRegulated && !r.normal),
   t (x.kind== .film),t (x.kind== .recordedSound),t r.oldRegime,t r.actualPre86Disqualification,
   t r.shiftedPre86Test,t (r.shiftedPre86Test && r.oldException),t r.real,
   t (r.firstYearOldDeduction>r.firstYearHalfYearDeduction),baseLine r.shiftedPre86Test r.firstYearOldDeduction,
   baseLine r.shiftedPre86Test r.firstYearHalfYearDeduction,t r.post86AppliedToTransferor,
   taxLine r.oldRegime "Use pre-1986 section.",
   t alternative,t r.international,t te,bond,t execOrder,t r.electADS,t r.requiredReal,t r.requiredFarm,
   alternativeLife,alternativeLife,taxLine alternative "Straight line, zero salvage.",
   taxLine alternative "Keep the §168(d) convention.",numbers alternative x.ads,
   rateAtRow (te && r.tenant.useGranted) (5*r.tenant.months r.real) 4,
   numbers (alternative && x.specialPeriods.isSome) x.ads,
   numbers (alternative && x.technology) 60,numbers (alternative && x.kind== .auto) 60,
   numbers (alternative && x.kind== .noLifeReal1245 && x.classLifeMonths==0) 480,
   t exception,foreign .registeredUSFlight,foreign .carrierRollingStock ++ foreign .usRollingStock,
   foreign .carrierRollingStock,foreign .usRollingStock,foreign .documentedCommerceVessel,
   foreign .crossBorderUSVehicle,foreign .crossBorderUSContainer,foreign .usShelfResources,
   foreign .possessionException,foreign .usCommunicationsSatellite,foreign .domesticTelephoneLink,
   foreign .usOceanResources,foreign .usOceanEnergy,foreign .usLaunch,
   t r.northWestWatersExcludingSouthAmerica,bond,bond,baseLine f r.earlierPlacedCosts ++ bond,
   t r.qualifiedResidential142,t (r.tradeRestrictions || r.discriminatoryActs),t r.tradeRestrictions,
   t r.discriminatoryActs,t execOrder,t r.importedAsset,t r.completedOutsideUS,
   rateAtRow (r.basisUSValueBPIncludingPossessions<5000) r.basisUSValueBPIncludingPossessions 10000,
   taxLine execOrder "Include possessions in domestic value.",
   taxLine r.electADS (if r.real then "May elect per property." else "Apply class election for service year."),
   taxLine r.electADS "Irrevocable.",t r.requiredReal] ++ r.tenant.lines x

def reservationLines (r : RecoveryElection) (f : Bool) : List EstimateLine :=
  let q := r.applies && r.tribalAsset f
  let u := q && !r.optOut168j && !r.electADS
  let recovery := numbers u (reservationMonths r.asset.gds)
  let t := metTest
  [recovery,recovery,taxLine q "No §56 adjustment.",t q,t q,t r.activeOnSite,t (!r.regularOffReservationUse),
   t (!r.related465Seller),t (!r.gaming),t (r.required f),t (r.electADS && !r.required f),t r.required280F,
   t r.outsideLink,t (r.tribalInfrastructure && r.availableToPublic && r.activeOnSite),
   t r.tribalInfrastructure,t r.availableToPublic,t r.activeOnSite,t r.tribalInfrastructure,
   t r.realRentalOnReservation,t r.reservation,t r.financingActReservation,t r.welfareActReservation,
   t r.oklahomaQualifyingFormerReservation,taxLine r.reservation "Use incorporated versions at enactment.",
   taxLine r.optOut168j "Irrevocable class election.",t (r.asset.placed.year>2021)]
end RecoveryElection

theorem partial_bond_proceeds (r : RecoveryElection) (b : Nat) :
    r.part103 b + (b - r.part103 b) = b := by
  unfold RecoveryElection.part103
  split <;> omega

end TaxLaw.IncomeDeductionsLaw
