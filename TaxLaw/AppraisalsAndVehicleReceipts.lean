import TaxLaw.InterestsInDonativeTrusts

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Charity
open California (Date)

inductive GiftVehicle where
  | road | boat | plane | other
  deriving DecidableEq,Repr,ToJson,FromJson

structure VehicleEvidence where
  kind : GiftVehicle := .other
  inventory : Bool := false
  claim : Nat := 0
  saleWithoutSubstantialUseOrImprovement : Option Date := none
  approvedCharitableSaleException : Bool := false
  providedOn : Option Date := none
  filedWithReturn : Bool := false
  donorIdentified : Bool := false
  vehicleIdentified : Bool := false
  armLengthUnrelated : Bool := false
  grossProceeds : Option Nat := none
  statedGrossLimit : Bool := false
  intendedUseAndDuration : Bool := false
  noTransferBeforeCompletion : Bool := false
  considerationDisclosed : Bool := false
  estimateOrReligiousStatement : Bool := false
  deriving Repr,ToJson,FromJson

def vehicleClaim (x : VehicleEvidence) := x.kind != .other && !x.inventory && x.claim>500
def vehicleSale (x : VehicleEvidence) :=
  x.saleWithoutSubstantialUseOrImprovement.isSome && !x.approvedCharitableSaleException
def saleAcknowledged (x : VehicleEvidence) :=
  x.armLengthUnrelated && x.grossProceeds.isSome && x.statedGrossLimit
def vehicleContents (x : VehicleEvidence) :=
  x.donorIdentified && x.vehicleIdentified && x.considerationDisclosed && x.estimateOrReligiousStatement &&
    (if vehicleSale x then saleAcknowledged x else
      x.intendedUseAndDuration && (x.noTransferBeforeCompletion || x.approvedCharitableSaleException))
def startVehiclePeriod (made : Date) (x : VehicleEvidence) :=
  if vehicleSale x then x.saleWithoutSubstantialUseOrImprovement.getD made else made
def timelyVehicle (made : Date) (x : VehicleEvidence) :=
  made.valid && x.saleWithoutSubstantialUseOrImprovement.all (fun sold => sold.valid && made.stamp≤sold.stamp) &&
    x.providedOn.any fun given =>
      specialVehicleDocument (startVehiclePeriod made x) given (vehicleContents x) x.filedWithReturn

def vehicleRows (g : Gift) (x : VehicleEvidence) : List EstimateLine :=
  let kind := x.kind != .other
  let a := vehicleClaim x
  let sale := a && vehicleSale x
  let kept := a && !sale
  let d := startVehiclePeriod g.date x
  let ok := timelyVehicle g.date x
  let value := automobile ok x.approvedCharitableSaleException (generalReceipt g.federal) sale
      x.claim (x.grossProceeds.getD 0)
  [baseLine a value,taxLine a "Special acknowledgment replaces section 170(f)(8)" ++
     taxUnless a ok "Deny for missing timely filed acknowledgment",
   baseLine sale (min x.claim (x.grossProceeds.getD 0)),taxLine (a && vehicleContents x) "Required contents present",
   taxLine (a && x.donorIdentified) "Name and taxpayer number",taxLine (a && x.vehicleIdentified) "Vehicle identification",
   taxLine sale "Immediate sale disclosures", taxLine (sale && x.armLengthUnrelated) "Unrelated arm's length sale",
   baseLine (sale && x.grossProceeds.isSome) (x.grossProceeds.getD 0),taxLine (sale && x.statedGrossLimit) "Proceeds cap stated",
   taxLine kept "Other acknowledgment",taxLine (kept && x.intendedUseAndDuration) "Planned use and duration",
   taxUnless kept x.approvedCharitableSaleException "Promise to retain until completion",
   taxLine (a && x.considerationDisclosed) "Disclose consideration",taxLine (a && x.estimateOrReligiousStatement) "Provide value or statement",
   quarterDate (a && d.valid) (California.Statute.plusDays 30 d),quarterDate sale d,quarterDate kept d,
   taxLine a "Donee reports information to Secretary",taxLine (kind && !x.inventory) "Qualified vehicle",
   taxLine (x.kind==.road) "Public road vehicle",taxLine (x.kind==.boat) "Boat",taxLine (x.kind==.plane) "Aircraft",
   taxLine (kind && x.inventory) "Exclude section 1221(a)(1) property",
   taxLine (a && x.approvedCharitableSaleException) "Approved direct charitable-purpose sale exception"]

structure PropertyAppraiser where
  designationOrMinimumEducation : Bool
  regularlyPaid : Bool
  otherTreasuryQualifications : Bool
  demonstratedExpertiseWithType : Bool
  barredDuringThreeYears : Bool
  qualifiedUnderRules : Bool
  generallyAcceptedStandards : Bool
  deriving Repr,ToJson,FromJson,Inhabited

def acceptableExpert (x : PropertyAppraiser) :=
  x.designationOrMinimumEducation && x.regularlyPaid && x.otherTreasuryQualifications &&
    x.demonstratedExpertiseWithType && !x.barredDuringThreeYears
def acceptableValuation (x : PropertyAppraiser) :=
  x.qualifiedUnderRules && x.generallyAcceptedStandards && acceptableExpert x

structure ValuationFile where
  similarClaims : List Nat := []
  reasonableCauseWithoutWillfulNeglect : Bool := false
  cNotPersonalOrClose : Bool := false
  inventory : Bool := false
  throughPartnershipOrS : Bool := false
  expert : Option PropertyAppraiser := none
  deriving Repr,ToJson,FromJson

def combinedPropertyProof (g : Gift) (p : PropertyUse) (v : VehicleEvidence) (f : ValuationFile) : Appraisal :=
  let exempt := isMoney g.item || p.intellectualPropertyListed || f.inventory || market g.item ||
    (vehicleClaim v && vehicleSale v && timelyVehicle g.date v)
  ⟨f.similarClaims.sum,f.reasonableCauseWithoutWillfulNeglect,f.cNotPersonalOrClose,g.descriptionAndReturnDetails,
   exempt,g.qualifiedAppraisalObtainedAndReported && f.expert.any acceptableValuation,g.qualifiedAppraisalAttached⟩

def form8283Checks (g : Gift) (p : PropertyUse) (v : VehicleEvidence) (f : ValuationFile) : List EstimateLine :=
  let r := combinedPropertyProof g p v f
  let total := r.similarItemsClaimAllDonees
  let property := !isMoney g.item
  let large := property && total>500
  let app := large && total>5000 && !r.exemptFromAppraisal
  let e := f.expert.getD default
  let check := fun (b : Bool) => taxLine (f.expert.isSome && b)
  [taxUnless large (requiredAppraisal r) "Deny for deficient property proof",
   taxLine r.exemptFromAppraisal "Excepted from valuation and attachment",
   taxLine (large && r.reasonableCauseNoWillfulNeglect) "Relief for reasonable cause",
   taxUnless large r.cNotCloselyHeldOrPersonalService "Include description and information",
   taxLine app "Obtain appraisal and submit details",taxLine (app && total>500000) "Attach appraisal",
   taxLine app "Apply qualified appraisal and appraiser rules",
   check (acceptableValuation e) "Qualified appraisal",check e.qualifiedUnderRules "Regulatory recognition",
   check (acceptableExpert e && e.generallyAcceptedStandards) "Qualified appraiser and accepted standards",
   check (acceptableExpert e) "Qualified appraiser",check e.designationOrMinimumEducation "Designation or experience",
   check e.regularlyPaid "Regular compensation",check e.otherTreasuryQualifications "Other requirements",
   check (e.demonstratedExpertiseWithType && !e.barredDuringThreeYears) "Eligible on this valuation",
   check e.demonstratedExpertiseWithType "Verifiable expertise",check (!e.barredDuringThreeYears) "No disqualifying bar",
   baseLine property total,taxLine (property && f.throughPartnershipOrS) "Test entity, deny owner",
   taxLine property "Secretary may prescribe regulations"]

def vehicleOn (day : Nat) : VehicleEvidence :=
  { kind:=.road, claim:=6000, saleWithoutSubstantialUseOrImprovement:=some ⟨2025,9,1⟩,
    providedOn:=some ⟨2025,10,day⟩,filedWithReturn:=true,donorIdentified:=true,vehicleIdentified:=true,
    armLengthUnrelated:=true,grossProceeds:=some 4400,statedGrossLimit:=true,considerationDisclosed:=true,
    estimateOrReligiousStatement:=true }

theorem vehicle_delivery_day :
    timelyVehicle ⟨2025,8,30⟩ (vehicleOn 1) ∧ ¬timelyVehicle ⟨2025,8,30⟩ (vehicleOn 2) := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
