import TaxLaw.AffordableCredit
import TaxLaw.ProjectCreditTerms

namespace TaxLaw.BusinessCreditsLaw
open Lean
open Incentives (Occupancy Tenancy)

inductive SetAside where
  | twentyFifty | ordinarySixty | designatedAverage
  deriving Repr, DecidableEq, ToJson, FromJson

structure ProjectTenancy where
  election : SetAside
  newYorkCity : Bool := false
  deepSkew142d4B : Bool := false
  ruralNonmetroFloor : Bool := false
  ownerOrRelatedResides : Bool := false
  publicOrNonprofitActionPlan : Bool := false
  transitionalHomelessProject24Months : Bool := false
  deriving Repr, ToJson, FromJson

/-- Annual HUD limits must match the election, locality, household size
    and unit designation. Use the national nonmetro floor only under
    §42(i)(8). Monthly rent converted to the corresponding annual rate. -/
structure RentalCharges where
  allPaymentsExceptPurchase : Nat
  exemptRentalAssistance : Nat := 0
  inseparableQualifiedSupport : Nat := 0
  remitted515 : Nat := 0
  utilityAllowance : Nat := 0
  refundablePurchasePayment : Nat := 0
  imputedByBedrooms : Nat
  initialImputedFloor : Nat
  federalAssistance : Nat := 0
  /-- Verified federal statutory adjustment caused only by increased
      tenant income. Enter counterfactual subsidy plus restricted rent. -/
  statutoryCombinedLimit : Option Nat := none
  deriving Repr, ToJson, FromJson

def exclusionsFromRent (x : RentalCharges) :=
  x.exemptRentalAssistance + x.inseparableQualifiedSupport + x.remitted515
def grossRestrictedRent (x : RentalCharges) :=
  x.allPaymentsExceptPurchase - exclusionsFromRent x + x.refundablePurchasePayment + x.utilityAllowance
def imputedRentLimit (x : RentalCharges) := max x.initialImputedFloor x.imputedByBedrooms
def rentFactsKnown (x : RentalCharges) :=
  exclusionsFromRent x ≤ x.allPaymentsExceptPurchase && x.federalAssistance ≤ x.exemptRentalAssistance
def specialRent (x : RentalCharges) :=
  x.federalAssistance > 0 &&
    x.statutoryCombinedLimit.any (fun n => x.federalAssistance + grossRestrictedRent x ≤ n)

inductive StudentUse where
  | ordinary | assistanceIV | formerFoster | jobTraining | eligibleSingleParent | marriedJoint | excluded
  deriving Repr, DecidableEq, ToJson, FromJson

structure NewApartmentTenant where
  comparableOrSmaller : Bool
  lowIncomeUnit : Bool
  qualifiedBeforeVacated : Bool
  income : Nat
  electionLimitForReplacement : Nat
  fortyPercentLimit : Nat
  deriving Repr, ToJson, FromJson

def replacementFails (x : ProjectTenancy) (n : NewApartmentTenant) :=
  let checkUnit := if x.deepSkew142d4B then n.lowIncomeUnit else n.comparableOrSmaller
  let cap := if !x.deepSkew142d4B then n.electionLimitForReplacement
    else if x.election == .designatedAverage then min n.fortyPercentLimit n.electionLimitForReplacement
    else n.fortyPercentLimit
  checkUnit && n.income > cap

/-- Vacant units require a separately established continuation or
    disaster rule. Use the qualifying income and rents for that rule.
    All deemed owner-occupied units are excluded from the numerator. -/
structure RentalUnit where
  area : Nat
  bedrooms : Nat
  occupiedOrContinued : Bool
  suitable : Bool
  nontransient : Bool
  monthlySingleRoom : Bool := false
  transitionalWithFullFacilities : Bool := false
  student : StudentUse := .ordinary
  ownerOccupied : Bool := false
  daysNotRented : Nat := 0
  designated : Nat := 60
  includedInAverageGroup : Bool := true
  charges : RentalCharges
  income : Nat
  householdLimit : Nat
  householdSixty : Nat
  initiallyQualified : Bool
  subsequentResidentsInBuilding : List NewApartmentTenant := []
  deriving Repr, ToJson, FromJson

def imputedHalfPersons (u : RentalUnit) := if u.bedrooms == 0 then 2 else 3*u.bedrooms

local instance (actual ceiling : Nat) : Decidable (Incentives.restrictedRent actual ceiling) :=
  inferInstanceAs (Decidable (10*actual ≤ 3*ceiling))

def validatedRent (u : RentalUnit) :=
  rentFactsKnown u.charges &&
  (decide (Incentives.restrictedRent (grossRestrictedRent u.charges) (imputedRentLimit u.charges)) ||
    (u.income > u.householdLimit && specialRent u.charges))

def increasedIncomeBase (p : ProjectTenancy) (u : RentalUnit) :=
  if p.election == .designatedAverage then max u.householdLimit u.householdSixty else u.householdLimit

def requiresNextUnit (p : ProjectTenancy) (u : RentalUnit) : Bool :=
  10*u.income > (if p.deepSkew142d4B then 17 else 14)*increasedIncomeBase p u

def retainsUnit (p : ProjectTenancy) (u : RentalUnit) :=
  u.income ≤ u.householdLimit || (u.initiallyQualified &&
    !(requiresNextUnit p u && u.subsequentResidentsInBuilding.any (replacementFails p)))

def activeTransition (p : ProjectTenancy) (u : RentalUnit) :=
  p.transitionalHomelessProject24Months && u.transitionalWithFullFacilities

def limitDesignated (n : Nat) := n%10 == 0 && n ≥ 20 && n ≤ 80
def unitQualifies (p : ProjectTenancy) (u : RentalUnit) :=
  u.occupiedOrContinued && u.suitable &&
  (u.nontransient || u.monthlySingleRoom || activeTransition p u) && u.student != .excluded &&
  !u.ownerOccupied && !(p.publicOrNonprofitActionPlan && u.daysNotRented ≥ 90) &&
  (p.election != .designatedAverage || (u.includedInAverageGroup && limitDesignated u.designated)) &&
  validatedRent u && retainsUnit p u

def restrictedUnits (p : ProjectTenancy) (us : List RentalUnit) :=
  if us.length ≤ 4 && p.ownerOrRelatedResides && !p.publicOrNonprofitActionPlan then []
  else us.filter (unitQualifies p)

def unitMeasures (p : ProjectTenancy) (us : List RentalUnit) : Occupancy :=
  let low := restrictedUnits p us
  ⟨us.length,low.length,(us.map RentalUnit.area).sum,(low.map RentalUnit.area).sum⟩

def housingFraction (p : ProjectTenancy) (o : Occupancy) :=
  let normal := Incentives.fractionBP o
  if p.publicOrNonprofitActionPlan then min normal (DRD.ratio 8000 o.allUnits o.qualifyingUnits)
  else normal

def asTenancy (p : ProjectTenancy) (designations : List Nat) : Tenancy :=
  match p.election with
  | .twentyFifty => .twentyFifty
  | .ordinarySixty => .fortySixty
  | .designatedAverage => .average designations

def meetsSetAside (p : ProjectTenancy) (o : Occupancy) (limits : List Nat) :=
  if !Incentives.measured o then false
  else if p.newYorkCity && p.election != .twentyFifty then
    4*o.qualifyingUnits ≥ o.allUnits && (p.election != .designatedAverage ||
      (limits.length == o.qualifyingUnits && limits.all limitDesignated && limits.sum ≤ 60*limits.length))
  else Incentives.cohort o (asTenancy p limits)

structure BuildingRoster where
  units : List RentalUnit
  /-- Other certified building counts for a properly identified project. -/
  otherResidentialUnits : Nat := 0
  otherLowIncomeUnits : Nat := 0
  otherDesignations : List Nat := []
  deriving Repr, ToJson, FromJson

def rosterMeasured (r : BuildingRoster) :=
  !r.units.isEmpty && r.units.all (fun u => u.area > 0 && rentFactsKnown u.charges) &&
  r.otherLowIncomeUnits ≤ r.otherResidentialUnits

def projectPasses (p : ProjectTenancy) (r : BuildingRoster) :=
  let low := restrictedUnits p r.units
  let allCount := r.units.length + r.otherResidentialUnits
  let count := low.length + r.otherLowIncomeUnits
  meetsSetAside p ⟨allCount,count,allCount,count⟩ (low.map RentalUnit.designated ++ r.otherDesignations)

def sixtyProject : ProjectTenancy := {election := .ordinarySixty}
def testApartment (earnings : Nat) : RentalUnit :=
  {area := 1000,bedrooms := 2,occupiedOrContinued := true,suitable := true,nontransient := true,
   charges := {allPaymentsExceptPurchase := 16000,utilityAllowance := 2000,
               imputedByBedrooms := 60000,initialImputedFloor := 60000},
   income := earnings,householdLimit := 60000,householdSixty := 60000,initiallyQualified := true,
   subsequentResidentsInBuilding := [⟨true,true,true,65000,60000,40000⟩]}

theorem occupancy_thresholds :
    unitQualifies sixtyProject (testApartment 84000) = true ∧
    unitQualifies sixtyProject (testApartment 84001) = false ∧
    unitQualifies {sixtyProject with deepSkew142d4B := true} (testApartment 102000) = true ∧
    unitQualifies {sixtyProject with deepSkew142d4B := true} (testApartment 102001) = false ∧
    validatedRent {testApartment 45000 with
      charges := {(testApartment 45000).charges with utilityAllowance := 2001}} = false :=
  by decide +kernel

theorem designation_thresholds :
    meetsSetAside {election := .designatedAverage} ⟨5,2,300,100⟩ [40,80] = true ∧
    meetsSetAside {election := .designatedAverage} ⟨5,2,300,100⟩ [50,80] = false ∧
    meetsSetAside {election := .designatedAverage,newYorkCity := true} ⟨8,2,600,100⟩ [40,80] = true ∧
    meetsSetAside sixtyProject ⟨8,2,600,100⟩ [] = false := by decide +kernel

end TaxLaw.BusinessCreditsLaw
