import TaxLaw.UseFuelVendorObligations
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
inductive SoleFuelOperation where
  | privatePassengerMotorVehicle (automobile : Bool)
  | commercial (unladenPounds : Nat)
  | rentedPrivateTwoAxleTruck (days : Nat)
  | interstateTrip (rig : FuelSale.Rig)
  | other
  deriving Repr, ToJson, FromJson
structure UserFuelReturn where
  quarterDay : Date
  uses : List RoadFuelAssessment
  soleUse : SoleFuelOperation
  allLocalFuelFromVendorIntoPropulsionTank : Bool
  vendorPermitCurrent : Bool
  operatesAcrossStateOrNationalBorder : Bool
  taxableOperationsOnlyPrivatePassengerAutomobile : Bool := false
  tripCoversAllOperations : Option TripEntry := none
  leasedVehicle : Bool := false
  boardFindsAgencyAdministrativelyNecessary : Bool := false
  otherUseOutsidePeriodContinues : Bool := false
  permittedCreditCents : Nat := 0
  deriving Repr, ToJson, FromJson
def userExcused8608 (x : UserFuelReturn) :=
  let test := FuelSale.noUseFiling x.allLocalFuelFromVendorIntoPropulsionTank
  match x.soleUse with
  | .privatePassengerMotorVehicle _ => test true false false false 0 0
  | .commercial weight => test false true false false weight 0
  | .rentedPrivateTwoAxleTruck days => test false false true false 0 days
  | .interstateTrip rig => test false false false (x.operatesAcrossStateOrNationalBorder && !FuelSale.qualified rig) 0 0
  | .other => false
def privateAutomobile8752 (x : UserFuelReturn) :=
  let onlyAuto := match x.soleUse with | .privatePassengerMotorVehicle true => true | _ => false
  (onlyAuto || x.taxableOperationsOnlyPrivatePassengerAutomobile) &&
    x.allLocalFuelFromVendorIntoPropulsionTank && x.vendorPermitCurrent
def inUseQuarter (x : UserFuelReturn) (v : RoadFuelAssessment) :=
  v.day.year == x.quarterDay.year && v.day.quarter == x.quarterDay.quarter
def activeUserFuel (x : UserFuelReturn) :=
  x.otherUseOutsidePeriodContinues || x.uses.any (fun v => inUseQuarter x v && roadFuelSubject v)
def coveredQuarterByTrip (x : UserFuelReturn) :=
  x.uses.any (inUseQuarter x) && x.tripCoversAllOperations.any (fun t => tripPassRelief false t &&
    x.uses.all (fun v => !inUseQuarter x v || passCurrent t.pass v.day))
def useFuelReturnRequired (x : UserFuelReturn) :=
  activeUserFuel x && !userExcused8608 x && !privateAutomobile8752 x && !coveredQuarterByTrip x
def fuelUserTax (x : UserFuelReturn) : Option Rat := do
  guard (x.quarterDay.valid && x.uses.all (·.day.valid))
  let taxes ← (x.uses.filter (inUseQuarter x)).mapM roadFuelOwed
  return taxes.sum - (x.permittedCreditCents : Rat)
def userFuelReports (src : String) (x : UserFuelReturn) : Plan RegionalEffect :=
  let active := activeUserFuel x
  let time := x.quarterDay.valid && x.uses.all (·.day.valid)
  let must := time && useFuelReturnRequired x
  let tax := fuelUserTax x
  let verify := [clause (!time) False (RegionalEffect.review "Confirm the reporting quarter and dated use records.")]
  ⟨src,if src == "8608" then [regionalRow (time && active) "Included as a use-fuel user." ++ verify,
    regionalRow (time && active && userExcused8608 x) "Outside the user-permit and general user-return articles.",
    regionalRow (x.leasedVehicle && x.boardFindsAgencyAdministrativelyNecessary)
       "The board may treat the lessor as agent for the leased vehicle and qualify the lessee as user."]
   else [regionalRow must "File a prescribed authenticated return with tax due and other required information. Check any controlling IFTA or special filing rule." ++ verify ++
     [clause must False (.deadline (Merchants.quarterDue x.quarterDay)),
      clause (must && tax.isSome) False (regionalMoney (max 0 (tax.getD 0))),
      clause (must && tax.isNone) False (.review "Verify use amounts, statutory units and permitted credits."),
      clause (active && (userExcused8608 x || coveredQuarterByTrip x)) False (.instruction "Use the section 8608 or 8708 exception.")],
    regionalRow (active && privateAutomobile8752 x)
      "Private automobile only, with qualified in-tank sources. Exclude this user from section 8752."]⟩
def useReturnCase : UserFuelReturn :=
  { quarterDay := ⟨2025,7,1⟩, uses := [ordinaryRoadCase], soleUse := .commercial 7000,
    allLocalFuelFromVendorIntoPropulsionTank := true, vendorPermitCurrent := true, operatesAcrossStateOrNationalBorder := false }
theorem user_weight_and_rental_bounds :
    useFuelReturnRequired useReturnCase ∧ !useFuelReturnRequired {useReturnCase with soleUse := .commercial 6999} ∧
    userExcused8608 {useReturnCase with soleUse := .rentedPrivateTwoAxleTruck 30} ∧
    !userExcused8608 {useReturnCase with soleUse := .rentedPrivateTwoAxleTruck 31} ∧
    fuelUserTax useReturnCase = some 18 ∧ Merchants.quarterDue useReturnCase.quarterDay = ⟨2025,10,31⟩ := by decide +kernel
theorem sole_taxable_use_can_be_narrower :
    let x := {useReturnCase with soleUse := .other, taxableOperationsOnlyPrivatePassengerAutomobile := true}
    !userExcused8608 x ∧ privateAutomobile8752 x ∧ !useFuelReturnRequired x ∧
    useFuelReturnRequired {x with vendorPermitCurrent := false} := by decide +kernel

structure UseFuelFund where
  depositsCents : Nat
  authorizedRefundsCents : Nat
  deriving Repr, ToJson, FromJson
def fuelHighwayFund (x : UseFuelFund) := x.depositsCents-x.authorizedRefundsCents
def fuelFundRows (src : String) (x : UseFuelFund) : Plan Effect :=
  let enough := x.authorizedRefundsCents ≤ x.depositsCents
  ⟨src,[directRow true "Appropriate deposits under this part." ++
      [clause (!enough) False (.review "Reconcile authorized refunds and available funds.")],
    directRow true "Pay authorized refunds." ++ [clause enough False (.cents x.authorizedRefundsCents)],
    directRow true "Credit the Highway Users Tax Account in the Transportation Tax Fund as provided by this chapter." ++
      [clause enough False (.cents (fuelHighwayFund x))]]⟩
theorem fuel_highway_appropriation (x : UseFuelFund) (h : x.authorizedRefundsCents ≤ x.depositsCents) :
    fuelHighwayFund x + x.authorizedRefundsCents = x.depositsCents := by unfold fuelHighwayFund; omega
end TaxLaw.StateProcedureLaw
