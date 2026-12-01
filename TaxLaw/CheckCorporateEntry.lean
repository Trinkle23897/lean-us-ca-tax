import TaxLaw.CheckCorporateVehicleStatus

namespace TaxLaw.CheckCorporate
open StatutoryCheck Lean
open California (Date)

structure BorderEntry where
  facts : Traveler
  boughtOutside : Bool
  bindingContract : Option Date
  entered : Date
  repair : Restoration
  documentsEstablishPurchaseForOutsideUseFirstTwelveMonths : Bool
  deriving Repr, ToJson, FromJson

def inspectEntry (x : BorderEntry) :=
  let t := x.facts
  let p := t.acquisition
  validServiceDates p && x.bindingContract.all (fun d => d.valid && d.stamp ≤ p.purchase.stamp) &&
    p.purchase.stamp ≤ x.entered.stamp &&
    x.repair.vehicleReturnedOutsideOn.all (fun d => d.valid && x.entered.stamp ≤ d.stamp) &&
    t.interestHeldByResidents516.valid &&
    (t.purchaserKind != .closeCorpOrLLC || 0 < t.interestHeldByResidents516.denominator) &&
    t.inStateTimeDuringFirstYear.valid && 0 < t.inStateTimeDuringFirstYear.denominator &&
    t.commercialInterstateOrForeignUseDuringSixMonthsAfterEntry.valid

def earlierDeal (x : BorderEntry) :=
  x.facts.acquisition.purchase.stamp ≤ 20080930 || x.bindingContract.any (fun d => d.stamp ≤ 20080930)

def Grandfathered (x : BorderEntry) :=
  (∃ d, x.bindingContract = some d ∧ d.stamp ≤ 20080930) ∨ x.facts.acquisition.purchase.stamp ≤ 20080930

def exemptCommerce (x : BorderEntry) :=
  x.facts.commercialInterstateOrForeignUseDuringSixMonthsAfterEntry.atLeastHalf

def InCommerce (x : BorderEntry) :=
  let r := x.facts.commercialInterstateOrForeignUseDuringSixMonthsAfterEntry
  r.denominator > 0 ∧ 50*r.denominator ≤ 100*r.numerator

def timelyEntry (x : BorderEntry) :=
  x.boughtOutside && Procedure.withinMonths x.facts.acquisition.purchase 12 x.entered

def WithinTwelveMonths (x : BorderEntry) :=
  x.facts.acquisition.purchase.stamp ≤ x.entered.stamp ∧
    x.entered.stamp ≤ (Procedure.months x.facts.acquisition.purchase 12).stamp ∧ x.boughtOutside

def establishesContrary (x : BorderEntry) :=
  x.documentsEstablishPurchaseForOutsideUseFirstTwelveMonths ||
    repairs30 x.repair x.facts.acquisition.asset x.entered

def DocumentaryEvidence (x : BorderEntry) :=
  CarWarranty x.repair x.facts.acquisition.asset x.entered ∨
    x.documentsEstablishPurchaseForOutsideUseFirstTwelveMonths

theorem grandfather_date (x : BorderEntry) : earlierDeal x ↔ Grandfathered x := by
  cases h : x.bindingContract <;> simp [earlierDeal,Grandfathered,h,or_comm]

theorem commercial_distance_or_time (x : BorderEntry) : exemptCommerce x ↔ InCommerce x := by
  simp [exemptCommerce,InCommerce,Share.atLeastHalf]
  omega

theorem months_and_intent (x : BorderEntry) :
    (timelyEntry x ↔ WithinTwelveMonths x) ∧ (establishesContrary x ↔ DocumentaryEvidence x) := by
  simp [timelyEntry,Procedure.withinMonths,WithinTwelveMonths,
        establishesContrary,DocumentaryEvidence,travel_time_included]
  grind

def modernTrigger (x : BorderEntry) :=
  timelyEntry x && !earlierDeal x && !serviceException x.facts.acquisition &&
    !exemptCommerce x && !facility x.repair x.facts.acquisition.asset && localLink x.facts

def Rebuttable (x : BorderEntry) :=
  WithinTwelveMonths x ∧ CaliforniaTest x.facts ∧ ¬Grandfathered x ∧
    ¬InCommerce x ∧ ¬BeforeDischarge x.facts.acquisition ∧ ¬Repair x.repair x.facts.acquisition.asset

theorem four_triggers_and_exclusions (x : BorderEntry) : modernTrigger x ↔ Rebuttable x := by
  have h := (months_and_intent x).1
  simp [modernTrigger,Rebuttable,←h,←resident_or_actual_use,←grandfather_date,
    ←commercial_distance_or_time,←service_at_purchase,←facility_credentials]
  grind

structure EntryStatus where
  cannotApplyAB1452Amendments : Bool
  residentFor6248In2025 : Bool
  activeDutyException : Bool
  interstateOrForeignCommercialUse : Bool
  broughtSolelyForEligibleVesselOrAircraftWork : Bool
  presumptionArose : Bool
  documentaryRebuttalSucceeded : Bool
  deemedCaliforniaPurposeAndUseTaxUnder6248a : Bool
  deriving Repr, DecidableEq, ToJson

def arrival2025 (x : BorderEntry) : EntryStatus :=
  let p := modernTrigger x
  let evidence := establishesContrary x
  ⟨earlierDeal x,counts2025 x.facts,serviceException x.facts.acquisition,
   exemptCommerce x,facility x.repair x.facts.acquisition.asset,p,p && evidence,p && !evidence⟩

def ArrivalFindings (x : BorderEntry) (o : EntryStatus) :=
  (o.cannotApplyAB1452Amendments ↔ Grandfathered x) ∧
  (o.residentFor6248In2025 ↔ ResidentBeforeSB1406 x.facts) ∧
  (o.activeDutyException ↔ BeforeDischarge x.facts.acquisition) ∧
  (o.interstateOrForeignCommercialUse ↔ InCommerce x) ∧
  (o.broughtSolelyForEligibleVesselOrAircraftWork ↔ Repair x.repair x.facts.acquisition.asset) ∧
  (o.presumptionArose ↔ Rebuttable x) ∧
  (o.documentaryRebuttalSucceeded ↔ o.presumptionArose ∧ DocumentaryEvidence x) ∧
  (o.deemedCaliforniaPurposeAndUseTaxUnder6248a ↔ o.presumptionArose ∧ ¬o.documentaryRebuttalSucceeded)

def oldEntry := "CA:6248@RTC6248.20117275"
def newEntry := "CA:6248@RTC6248.202610362"
def borderGap := "Entry and contract dates, resident ownership, repair documents and full measurement periods"
def borderVehicle (x : BorderEntry) :=
  requireFacts (inspectEntry x) borderGap <| underText oldEntry newEntry x.entered (arrival2025 x)
def PriorUse (x : BorderEntry) (y : Outcome (Enactment EntryStatus)) :=
  Supported (inspectEntry x) borderGap (VersionOf (oldEntry = ·) newEntry x.entered (ArrivalFindings x) y) y

theorem pre_amendment_vehicle (x : BorderEntry) (y : Outcome (Enactment EntryStatus)) :
    borderVehicle x = y ↔ PriorUse x y := by
  apply supported Iff.rfl
  apply edition (by simp)
  intro r
  have h := (months_and_intent x).2
  cases r
  simp [arrival2025,ArrivalFindings,←four_triggers_and_exclusions,←h,←beneficial_percentage,
    ←grandfather_date,←commercial_distance_or_time,←service_at_purchase,←facility_credentials]
  grind (splits := 30)

def newVisit : BorderEntry :=
  ⟨⟨⟨.vehicle,⟨2024,8,15⟩,false,none,false⟩,.closeCorpOrLLC,false,⟨1,2⟩,
    false,false,⟨100,365⟩,⟨0,0⟩⟩,true,none,⟨2025,5,1⟩,
    ⟨true,true,false,false,false,false,false,some ⟨2025,5,30⟩,true,true⟩,false⟩
def importedVehicle := rule PriorUse borderVehicle pre_amendment_vehicle newVisit

theorem owner_fraction_and_travel :
    (arrival2025 newVisit).documentaryRebuttalSucceeded ∧
    (arrival2025 {newVisit with
       repair := {newVisit.repair with vehicleReturnedOutsideOn := some ⟨2025,5,31⟩}}).deemedCaliforniaPurposeAndUseTaxUnder6248a ∧
    (arrival2025 {newVisit with
       repair := {newVisit.repair with vehicleEntryAndUseExclusivelyForWarrantyOrRepair := false}}).deemedCaliforniaPurposeAndUseTaxUnder6248a ∧
    ¬(arrival2025 {newVisit with facts := {newVisit.facts with purchaserKind := .partnershipLPOrLLP}}).presumptionArose := by
  decide +kernel

end TaxLaw.CheckCorporate
