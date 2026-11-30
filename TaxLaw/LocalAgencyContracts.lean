import TaxLaw.AgencyServiceCosts
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure RegionalServiceReport where
  agency : AllocatingAgency
  boardAdministrationCents : Nat
  reimbursedCents : Nat
  countyReceiptsCents : Nat
  budgetTransportation99200Cents : Nat
  budgetController99200Cents : Nat
  licensedVehicleVesselOrAircraftDealer : Bool
  californiaSellersPermit : Bool
  deriving Repr, ToJson, FromJson
def serviceReportRows (key : String) (x : RegionalServiceReport) : Plan RegionalEffect :=
  let transfer := x.agency == .county || x.agency == .cityAndCounty
  let charge := x.budgetTransportation99200Cents + x.budgetController99200Cents
  let valid := decide (x.reimbursedCents ≤ x.boardAdministrationCents)
  match key with
  | "7204.4" => ⟨key,[[clause transfer False (.cents charge),
      clause transfer False (.cents ((x.countyReceiptsCents : Int)-charge)),
      clause transfer False (.instruction "Deduct the Transportation Director's and Controller's Budget Act charges for Public Utilities Code §99200 services.")]]⟩
  | "7273.2" => ⟨key,[[clause True False (.instruction "Prepare the annual report of reimbursed and unreimbursed district administration costs."),
      clause valid False (.cents x.reimbursedCents),
      clause valid False (.cents (x.boardAdministrationCents-x.reimbursedCents)),
      clause (¬valid) False (.review "Reconcile annual reimbursements to incurred costs.")]]⟩
  | _ => ⟨key,[regionalRow (x.licensedVehicleVesselOrAircraftDealer && x.californiaSellersPermit)
      "Make each taxed district's city, county and applicable rate information available to the dealer."]⟩
def reportServicesExample : RegionalServiceReport :=
  ⟨.county,1000000,700000,10000000,500,700,true,true⟩

-- Stats. 1996, ch. 940, §4, at 5317. The §7203.5 amendment operates
-- only after §7282.3 has been held inapplicable to charter cities.
-- One additional levy is considered at a time.
structure AdministrationTerm where
  date : Date
  heldInapplicableToCharterCitiesOn : Option Date
  agency : AllocatingAgency
  charterCity : Bool
  ordinance : Local.Ordinance
  taxOnLodgingPrivilege : Bool
  under7280 : Bool
  amountForFoodOrDrinkSubjectToPartOneCents : Nat
  writtenReasonsAndEffectiveDateMailed : Bool
  specifiedEffectiveDate : Option Date
  authorizedSubstantiallyDifferentTax : Bool
  deriving Repr, ToJson, FromJson
def conditionalCityAmendment (q : AdministrationTerm) :=
  q.date.valid && q.date.year ≥ 1997 &&
    q.heldInapplicableToCharterCitiesOn.any (fun d => d.valid && civilDay d ≤ civilDay q.date)
def contractEra (q : AdministrationTerm) (newText : Bool) :=
  q.date.valid && q.date.year ≥ 1982 &&
    !q.heldInapplicableToCharterCitiesOn.any (fun d => !d.valid) &&
    conditionalCityAmendment q == newText
def administrationFacts (q : AdministrationTerm) : Local.Ordinance :=
  {q.ordinance with
    foodSubjectToPartOneAndOccupancy := q.taxOnLodgingPrivilege &&
       q.ordinance.foodSubjectToPartOneAndOccupancy && q.amountForFoodOrDrinkSubjectToPartOneCents > 0
    motorFuel99500or9501 := cityOrCountyAgency q.agency && q.ordinance.motorFuel99500or9501
    districtTaxAdministeredPart16 := cityOrCountyAgency q.agency && q.ordinance.districtTaxAdministeredPart16}
def terminationRequired (q : AdministrationTerm) (newText : Bool) :=
  let subject := if newText then cityOrCountyAgency q.agency else burnsAgency q.agency
  subject && contractEra q newText && Local.discontinue newText (administrationFacts q)
def administrationTermRow (q : AdministrationTerm) (newText : Bool) : List (Norm RegionalEffect) :=
  let endIt := terminationRequired q newText
  let x := administrationFacts q
  let notice := endIt && q.writtenReasonsAndEffectiveDateMailed && x.compliantNoticeSent.valid
  let action := Local.terminate newText x
  let first := Local.qOnAfter (California.Statute.plusDays 30 x.compliantNoticeSent)
  let scheduled := notice && q.specifiedEffectiveDate.any (fun d => d.valid && civilDay first ≤ civilDay d)
  let uncured := scheduled && !x.curedWithinNotice
  let returning := x.causeRemovedAndNewContractExecuted.any (fun d => d.valid &&
    civilDay (q.specifiedEffectiveDate.getD first) ≤ civilDay d)
  [clause endIt False (.instruction "Mail written notice of the reasons and effective date of termination."),
   clause notice False (.begins first),
   clause (endIt && !scheduled) False (.review "Verify the mailed notice and earliest lawful termination date."),
   clause uncured False (.instruction "Stop administration until cure and a new contract. No ordinance conforms to this part while administration is suspended."),
   clause (uncured && returning && action.earliestResumption.isSome) False
       (.begins (action.earliestResumption.getD first))]
def localTerminationRows (key : String) (newText : Bool) (q : AdministrationTerm) : Plan RegionalEffect :=
  let x := administrationFacts q
  let active := contractEra q newText && (if newText then cityOrCountyAgency q.agency else burnsAgency q.agency)
  let lodging := active && newText && Local.lodging x
  let stop := terminationRequired q newText
  let action := regionalRow stop "Cease administration of the local sales or use tax ordinance and terminate the contract."
  let notice := administrationTermRow q newText
  let different := [clause (active && q.authorizedSubstantiallyDifferentTax) lodging
    (RegionalEffect.instruction "Other substantially different taxes authorized by constitution, statute or city charter remain permissible.")]
  if !newText then ⟨key,[action,notice,different]⟩ else
  ⟨key,[action,
    regionalRow lodging "Treat the occupancy levy on the qualifying food component as an additional sales or use tax.",
    regionalRow (active && x.guestAndInviteeOnlyFoodOrDrink) "Some food or beverages are provided only for guests and their invitees.",
    regionalRow (active && x.uniformCostIncludedInPrice) "The accommodation price includes their uniform cost, however stated.",
    regionalAmount (active && x.foodSubjectToPartOneAndOccupancy) q.amountForFoodOrDrinkSubjectToPartOneCents,
    regionalRow (active && x.allocationSeparatelyRecordedAndSupplied)
       "Operator supplies a reasonable separate allocation from receipts or accounting records.",
    regionalRow lodging "Apply regardless of the occupancy tax's name or source of authority.",
    regionalRow (active && x.predominantlyInnkeeperAndGuest)
       "Guest lodging is covered based on the predominant innkeeper relationship.",
    regionalRow active "Food products include all food and drinks, including alcoholic and carbonated beverages.",
    notice,different]⟩
def protectedFoodAmount (q : AdministrationTerm) :=
  q.date.valid && q.date.year ≥ 1997 && cityOrCountyAgency q.agency && q.under7280 &&
    !q.heldInapplicableToCharterCitiesOn.any (fun d => !d.valid) &&
    q.taxOnLodgingPrivilege && !(q.charterCity && conditionalCityAmendment q)
def localPreservationRows (key : String) (q : AdministrationTerm) : Plan RegionalEffect :=
  let x := administrationFacts q
  let city := cityOrCountyAgency q.agency
  if key == "7282.3" then ⟨key,[
    [clause (protectedFoodAmount q) False (.cents q.amountForFoodOrDrinkSubjectToPartOneCents),
     clause (protectedFoodAmount q) False (.instruction "Exclude the Part 1 food sales amount from any §7280 tax.")],
    [clause (city && q.date.valid && q.date.year ≥ 1997 && q.charterCity &&
         !q.heldInapplicableToCharterCitiesOn.any (fun d => !d.valid))
         (conditionalCityAmendment q) (.instruction "Apply §7282.3 also to charter cities."),
     clause (q.heldInapplicableToCharterCitiesOn.any (fun d => !d.valid)) False
         (.review "Verify the date of the charter-city decision.")],
    regionalRow (q.date.valid && q.date.year ≥ 1997) "All food and beverage products, including alcoholic and carbonated beverages, in any service setting."]⟩
  else ⟨key,[regionalRow (city && (if key == "7210" then x.motorFuel99500or9501
     else x.districtTaxAdministeredPart16))
     "Continue administering the local sales and use tax despite §7203.5."]⟩

def administrationCase (contingent : Bool) : AdministrationTerm :=
  ⟨⟨2025,1,3⟩,if contingent then some ⟨2025,1,1⟩ else none,.city,true,
    ⟨false,false,false,true,true,true,true,true,⟨2025,3,2⟩,false,some ⟨2025,7,1⟩⟩,
    true,true,1400,true,some ⟨2025,4,1⟩,true⟩
def additionalLevyExample (fuel : Bool) : AdministrationTerm :=
  let p := administrationCase false
  {p with ordinance := {p.ordinance with
    extraSalesUse := true
    motorFuel99500or9501 := fuel
    districtTaxAdministeredPart16 := !fuel}}
theorem hotel_act_is_conditional :
    protectedFoodAmount (administrationCase false) ∧
    ¬terminationRequired (administrationCase false) true ∧
    ¬protectedFoodAmount (administrationCase true) ∧ terminationRequired (administrationCase true) true ∧
    ¬terminationRequired (additionalLevyExample true) false ∧
    claimAt (decidePlan (localTerminationRows "7203.5" true (administrationCase true))) 9 1 =
        some (.enacted (.begins ⟨2025,4,1⟩)) ∧
    claimAt (decidePlan (localTerminationRows "7203.5" true (administrationCase true))) 9 4 =
        some (.enacted (.begins ⟨2025,10,1⟩)) := by decide +kernel
end TaxLaw.StateProcedureLaw
