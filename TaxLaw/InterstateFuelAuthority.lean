import TaxLaw.DatedCaliforniaFuelRates
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
inductive PassSource where
  | board | representative (authorized : Bool) | dmv (agreement : Bool) | other
  deriving Repr, ToJson, FromJson
def authorizedPassSource : PassSource → Bool
  | .board | .representative true | .dmv true => true | _ => false
inductive TripFuelSource where
  | broughtIntoStateInVehicleTank
  | boughtHereDeliveredToTank (vendorMadeDelivery dieselTaxPaid : Bool)
  | other
  deriving Repr, ToJson, FromJson
def approvedTripFuel (diesel : Bool) : TripFuelSource → Bool
  | .broughtIntoStateInVehicleTank => true
  | .boughtHereDeliveredToTank vendor paid => if diesel then paid else vendor
  | .other => false
structure FuelPass where
  issuer : PassSource
  issuedToUser : Bool
  start : Date
  allFuelOnTrip : List TripFuelSource
  deriving Repr, ToJson, FromJson
def passCurrent (q : FuelPass) (day : Date) :=
  q.issuedToUser && authorizedPassSource q.issuer && day.valid && q.start.valid &&
    (FuelSale.trip q.start day true).1
def qualifyingTripFuel (diesel : Bool) (q : FuelPass) :=
  !q.allFuelOnTrip.isEmpty && q.allFuelOnTrip.all (approvedTripFuel diesel)
structure TripEntry where
  pass : FuelPass
  day : Date
  vehicle : FuelSale.Rig
  usesFuelForPropulsionInCA : Bool
  operatesInAndOutside : Bool
  taxPaidToVendorOnFuelLeavingInTankCents : Nat
  deriving Repr, ToJson, FromJson
def isInterstateVehicle (diesel : Bool) (q : TripEntry) :=
  q.usesFuelForPropulsionInCA && q.operatesInAndOutside && (!diesel || FuelSale.qualified q.vehicle)
def tripPassRelief (diesel : Bool) (q : TripEntry) :=
  isInterstateVehicle diesel q && passCurrent q.pass q.day && FuelSale.qualified q.vehicle &&
    qualifyingTripFuel diesel q.pass
def roadPassRows (src : String) (q : TripEntry) : Plan FuelEffect :=
  let diesel := src == "60122"
  let eligible := isInterstateVehicle diesel q
  let operating := eligible && passCurrent q.pass q.day
  let issued := eligible && q.pass.issuedToUser && authorizedPassSource q.pass.issuer && q.pass.start.valid
  let taken := operating && FuelSale.qualified q.vehicle && q.taxPaidToVendorOnFuelLeavingInTankCents > 0
  ⟨src,[
    fuelTerm eligible "The board or its authorized representative may issue a fuel trip permit for entry." ++
    fuelTerm issued "Issuance fee and last day of the four consecutive days, including reentry." ++
    [clause issued False (.microDollars 30000000),clause issued False (.date (California.Statute.plusDays 3 q.pass.start)),
     clause operating False (.instruction "Permit in force for this entry or reentry."),
     clause (tripPassRelief diesel q) False (.instruction (if diesel then
       "Exclude the remaining provisions of this article and Article 1 beginning with section 60201."
       else "Exclude the remaining provisions of this article and Article 1 beginning with section 8751.")),
     clause taken False (.instruction "No refund of this vendor-paid tax on fuel taken out of California in the tank."),
     clause taken False (.microDollars (q.taxPaidToVendorOnFuelLeavingInTankCents*10000))],
    fuelTerm true "The board may authorize DMV issuance by interagency agreement."]⟩
def tripEntryCase : TripEntry :=
  ⟨⟨.dmv true,true,⟨2025,12,30⟩,[.broughtIntoStateInVehicleTank,.boughtHereDeliveredToTank true true]⟩,
    ⟨2026,1,2⟩,(FuelSale.travel true 0).rig,true,true,4600⟩
theorem trip_fuel_and_four_days :
    let q := tripEntryCase
    let unpaid := {q with pass := {q.pass with allFuelOnTrip := [.boughtHereDeliveredToTank true false]}}
    tripPassRelief true q ∧ !tripPassRelief true {q with day := ⟨2026,1,3⟩} ∧
    !tripPassRelief true unpaid ∧ tripPassRelief false unpaid ∧
    !tripPassRelief false {q with pass := {q.pass with issuer := .dmv false}} := by decide +kernel

inductive FuelPartner where
  | otherState | dc | canadianProvinceOrTerritory | otherGovernment | privateParty
  deriving DecidableEq, Repr, ToJson, FromJson
structure FuelAgreement where
  financeApproved : Bool
  party : FuelPartner
  counterpartActsDirectlyOrThroughAuthorizedAgency : Bool
  useOrDieselFuelHereOrSimilarForeignTax : Bool
  reciprocalAdministrationCollectionEnforcement : Bool
  forwardsToBeneficiaryJurisdiction : Bool
  boardPartyToAgreement : Bool
  regulationNecessary : Bool
  deriving Repr, ToJson, FromJson
def mayJoinFuelAgreement (q : FuelAgreement) :=
  q.financeApproved && q.party != .privateParty && q.counterpartActsDirectlyOrThroughAuthorizedAgency &&
    q.useOrDieselFuelHereOrSimilarForeignTax && q.reciprocalAdministrationCollectionEnforcement &&
    q.forwardsToBeneficiaryJurisdiction
def fuelAgreementRows (src : String) (q : FuelAgreement) : Plan Effect :=
  ⟨src,[directRow (mayJoinFuelAgreement q) "Board may join on behalf of California.",
    directRow q.useOrDieselFuelHereOrSimilarForeignTax "Part 3, Part 31 or similar motor fuel taxes are covered.",
    directRow (q.party != .privateParty && q.boardPartyToAgreement) "California and participating governmental jurisdictions are covered.",
    directRow (q.boardPartyToAgreement && q.regulationNecessary) "Board may adopt and enforce necessary implementing regulations."]⟩
theorem reciprocal_collection_requires_forwarding (q : FuelAgreement) (hf : q.forwardsToBeneficiaryJurisdiction = false) :
    mayJoinFuelAgreement q = false := by simp [mayJoinFuelAgreement,hf]

inductive FuelPactPower where
  | base | records | audits | exchange | identification | vehicles | bonds | reporting
  | collection | distribution | sanctions | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure FuelPactAction where
  proposed : FuelPactPower
  interstateCarrier : Bool
  violatedAgreement : Bool
  deriving Repr, ToJson, FromJson
def authorizedFuelPactPower (q : FuelPactAction) :=
  match q.proposed with
  | .base | .identification => q.interstateCarrier
  | .sanctions => q.interstateCarrier && q.violatedAgreement
  | .other => false | _ => true
def iftaPowersRows (src : String) (q : FuelPactAction) : Plan Effect :=
  let rule := fun (p : FuelPactPower) => directRow (p == q.proposed && authorizedFuelPactPower q)
  ⟨src,[directRow (authorizedFuelPactPower q) "The agreement may be used for this purpose.",
    rule .base "Determine base jurisdiction.",rule .records "Require records.",rule .audits "Specify audits.",
    rule .exchange "Set information exchange procedures.",rule .identification "Identify interstate carriers.",
    rule .vehicles "Define covered vehicles and fuels.",rule .bonds "Determine bond requirements.",
    rule .reporting "Specify reporting, return deadlines, interest, penalties and nonfiling provisions.",
    rule .collection "Specify collection of taxes, interest and penalties.",
    rule .distribution "Set distribution of taxes and interest collected or assessed.",
    rule .sanctions "Deny, suspend or cancel the violating carrier's benefits.",
    directRow true "Board may adopt administrative regulations."]⟩
theorem fuel_pact_sanction_limit :
    authorizedFuelPactPower ⟨.sanctions,true,true⟩ ∧ !authorizedFuelPactPower ⟨.sanctions,true,false⟩ ∧
    !authorizedFuelPactPower ⟨.sanctions,false,true⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
