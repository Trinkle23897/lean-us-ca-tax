import TaxLaw.MarketEntries
import TaxLaw.WelfareHousingAccounts
import TaxLaw.HousingLimits
import TaxLaw.EntityTimeliness

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive RecognizedHousingOwner where
  | tribe | designatedEntity | partnershipTribeGP | partnershipEntityGP
  deriving Repr, DecidableEq, ToJson, FromJson

structure EscapedTribalAssessment where
  initiallyGranted : Nat
  reviewIndicated : Bool := false
  assessorRecomputedOnSameLien : Bool := false
  grantIncorrectAndArticle4Applies : Bool := false
  failedRequiredNotice : Bool := false
  delinquentTaxCentsAndMonths : Option (List (Nat × Nat)) := none
  deriving Repr, ToJson, FromJson

structure TribalHousingProject where
  year : Nat := 2025
  county : String
  owner : RecognizedHousingOwner := .tribe
  recognizedOperatesAndOwns : Bool
  soleGeneralPartner : Bool := false
  designatedNonprofit : Bool := false
  reserved42 : Bool := false
  noInurement : Bool := false
  onlyLimitedPartnerBenefit : Bool := false
  legallyRestricted : Bool := false
  units : List ResidentialUnit
  assessedValue : Nat
  valuationOfEachPortionConfirmed : Bool := false
  filed : Option California.Date := none
  exceptionalFinalDay : Option California.Date := none
  nextLienClaimDeadline : Option California.Date := none
  recognitionDocument : Bool := false
  designationDocument : Bool := false
  restrictionDocument : Bool := false
  previousGrantSameCountyOwner : Bool := false
  previousGrantSamePropertyRestrictionContinues : Bool := false
  wholeAndPartIncludingIneligibleUnitsListed : Bool := false
  affidavitCertifiesListsOccupantsAndBothLimits : Bool := false
  tenantAffidavitsRetained : Bool := false
  benefitsFromLocalAgencyServices : Bool := false
  verifiedEstimatedCost : Nat := 0
  agreedPayment : Option Nat := none
  ordinaryAnnual270Applicable : Bool := false
  taxPenaltyInterestOnEligiblePortionCents : Option Nat := none
  correction : Option EscapedTribalAssessment := none
  deriving Repr, ToJson, FromJson

def tribalPartnership (x : TribalHousingProject) :=
  x.owner == .partnershipEntityGP || x.owner == .partnershipTribeGP

def designatedTribalOwner (x : TribalHousingProject) :=
  x.owner == .designatedEntity || x.owner == .partnershipEntityGP

def permittedTribalBeneficiary (x : TribalHousingProject) :=
  x.noInurement || (tribalPartnership x && x.reserved42 && x.onlyLimitedPartnerBenefit)

def tribalProjectBasis (x : TribalHousingProject) :=
  x.recognizedOperatesAndOwns && (!tribalPartnership x || (x.soleGeneralPartner && x.reserved42)) &&
    (!designatedTribalOwner x || x.designatedNonprofit) && permittedTribalBeneficiary x && x.legallyRestricted

def tribalUnitQualifies (x : TribalHousingProject) (u : ResidentialUnit) : Option Bool := do
  let rent := u.rent ≤ u.statutoryRent || u.tribalFundingRentLimit.any (u.rent ≤ ·)
  if !rent then return false
  if u.tenancy != .occupied then return u.reservedOrDesignated
  guard (u.members > 0)
  if u.tribalFundingIncomeLimit.any (u.householdIncome ≤ ·) then return true
  let band ← limitsAtLien x.year x.county u
  return decide (u.householdIncome ≤ band.lower)

def recognizesTribe (x : TribalHousingProject) :=
  x.previousGrantSameCountyOwner || x.recognitionDocument

def recognizesDesignation (x : TribalHousingProject) :=
  !designatedTribalOwner x || x.previousGrantSameCountyOwner || x.designationDocument

def tribalRestrictionDocument (x : TribalHousingProject) :=
  x.legallyRestricted && (x.previousGrantSamePropertyRestrictionContinues || x.restrictionDocument)

def supportingDocuments237 (x : TribalHousingProject) :=
  recognizesTribe x && recognizesDesignation x && tribalRestrictionDocument x

def completeTribalClaim (x : TribalHousingProject) :=
  supportingDocuments237 x && x.wholeAndPartIncludingIneligibleUnitsListed &&
    x.affidavitCertifiesListsOccupantsAndBothLimits

/-- February 15 moves to the next business day over the Presidents' Day
weekend. Local extensions and other years require a confirmed deadline.
https://www.boe.ca.gov/proptaxes/calendar.htm -/
def tribalClaimDeadline (x : TribalHousingProject) : Option California.Date :=
  if let some d := x.exceptionalFinalDay then
    if d.valid && d.stamp ≥ x.year*10000+215 then some d else none
  else if x.year == 2025 then some ⟨2025,2,18⟩
  else if x.year == 2026 then some ⟨2026,2,17⟩
  else if x.year == 2027 then some ⟨2027,2,16⟩
  else none

structure TribalAssessment where
  unitsQualified : Nat
  passesThirty : Bool
  assessedExemptionBeforeFiling : Nat
  annualDeadline : Option California.Date
  complete : Bool
  timely : Option Bool
  fullAnnualClaim : Bool
  retainedTaxCents : Option CountyRatio
  maximumPILOT : Option Nat
  offeredPaymentAuthorized : Option Bool
  review : Bool
  cancelNow : Nat
  escape : Nat
  penaltyOnAssessment : CountyRatio
  interestCents : Option CountyRatio
  deriving Repr, DecidableEq, ToJson

def tribalAssessment (x : TribalHousingProject) : Option TribalAssessment := do
  guard (x.year ≥ 2025 && !x.units.isEmpty && distinctUnitNumbers x.units &&
    x.valuationOfEachPortionConfirmed && (x.units.map (·.assignedAssessment)).sum ≤ x.assessedValue)
  let chosen ← x.units.filterM (tribalUnitQualifies x)
  let meets := WelfareLand.tribalMinimum chosen.length x.units.length
  let exempt := if tribalProjectBasis x && meets then (chosen.map (·.assignedAssessment)).sum else 0
  let deadline := tribalClaimDeadline x
  let filed := x.filed.filter fun d => d.valid && d.stamp ≥ x.year*10000+101
  let timely := deadline.bind fun d => filed.map fun f => decide (f.stamp ≤ d.stamp)
  let complete := completeTribalClaim x
  let retained := x.taxPenaltyInterestOnEligiblePortionCents.bind fun tax => do
    guard (exempt > 0 && complete && x.ordinaryAnnual270Applicable)
    let f ← filed
    let onTime ← timely
    if onTime then return (0,1)
    let next := x.nextLienClaimDeadline.getD ⟨x.year+1,1,1⟩
    guard (next.valid && next.stamp ≥ (x.year+1)*10000+101)
    let lost := if f.stamp ≤ next.stamp then 10 else 15
    return countyFraction (ParcelClaims.retained tax 365 lost) 36500
  let cap := if exempt > 0 && !tribalPartnership x && x.benefitsFromLocalAgencyServices
    then some x.verifiedEstimatedCost else none
  let permitted := x.agreedPayment.map fun v => cap.any (v ≤ ·)
  let canceled := (x.correction.map (fun c =>
    if c.assessorRecomputedOnSameLien then c.initiallyGranted-exempt else 0)).getD 0
  let escape := if x.correction.any (·.grantIncorrectAndArticle4Applies) then canceled else 0
  let penalty := if x.correction.any (·.failedRequiredNotice) then countyFraction escape 10 else (0,1)
  let interest := if escape == 0 then some (0,1) else do
    let entries ← x.correction.bind (·.delinquentTaxCentsAndMonths)
    return countyFraction ((entries.map (fun e => 3*e.1*e.2)).sum) 400
  let review := x.correction.any fun c => c.reviewIndicated || c.grantIncorrectAndArticle4Applies
  return ⟨chosen.length,meets,exempt,deadline,complete,timely,exempt > 0 && complete && timely == some true,
    retained,cap,permitted,review,canceled,escape,penalty,interest⟩

/-- Entries omit all personal identifiers. Amounts and unit numbers are compared
locally and only counts and sufficiency indicators leave this calculation. -/
structure RentAffidavitEntry where
  unitNumber : Nat
  householdIncome : Nat
  maximumRent : Nat
  actualRent : Nat
  amiPercentTimes100 : Option Nat := none
  otherRentBasisVerified : Bool := false
  deriving Repr, ToJson, FromJson

structure PrivateRentEvidence where
  signedAndAttached : Bool
  allOtherBoardInformation : Bool
  noPersonallyIdentifiableData : Bool
  units : List RentAffidavitEntry
  deriving Repr, ToJson, FromJson

structure EvidenceStatus where
  required : Bool
  unitCount : Nat
  listsAll : Bool
  anonymous : Bool
  incomes : Bool
  maxima : Bool
  rents : Bool
  basis : Bool
  sufficient : Bool
  confidential : Bool
  deriving Repr, DecidableEq, ToJson

def compareRentEvidence (basis required : Bool) (list : List ResidentialUnit)
    (document : Option PrivateRentEvidence) : EvidenceStatus :=
  let signed := document.any (fun e => e.signedAndAttached && e.allOtherBoardInformation)
  let entries := (document.map (·.units)).getD []
  let pair (u : ResidentialUnit) := entries.find? (·.unitNumber == u.number)
  let listed := required && signed && entries.length == list.length && list.all (fun u => (pair u).isSome)
  let anonymous := required && document.any (·.noPersonallyIdentifiableData)
  let incomes := listed && list.all fun u => (pair u).any (·.householdIncome == u.householdIncome)
  let maxima := listed && list.all fun u => (pair u).any (·.maximumRent == applicableWelfareRent u)
  let rents := listed && list.all fun u => (pair u).any (·.actualRent == u.rent)
  let determiner := listed && entries.all (fun e => e.amiPercentTimes100.isSome || e.otherRentBasisVerified)
  let sufficient := !required || (anonymous && incomes && maxima && rents && (!basis || determiner))
  ⟨required,list.length,listed,anonymous,incomes,maxima,rents,determiner,sufficient,required⟩

structure HousingEvidenceDecision where
  annual : EvidenceStatus
  continued : EvidenceStatus
  forFederalCredit : Nat
  forLandTrust : Nat
  forAgency : Nat
  eligibleExemption : CountyRatio
  supportedExemption : Option CountyRatio
  deriving Repr, DecidableEq, ToJson

def rentClaimEvidence (x : WelfareHousing) (ordinary continued : Option PrivateRentEvidence) :
    Option HousingEvidenceDecision := do
  let w ← welfareExemption x
  let covered := w.decisions.filter (fun t => w.qualified && t.counts && t.occupied)
  let extended := covered.filter (·.affidavit25915)
  let units (rs : List HousingUnitTreatment) :=
    x.units.filter (fun u => rs.any (·.number == u.number))
  let first := compareRentEvidence false w.capApplies (if w.capApplies then units covered else []) ordinary
  let second := compareRentEvidence true (!extended.isEmpty) (units extended) continued
  let count (k : ContinuedIncome) := (extended.filter (·.continuation == k)).length
  let supported := if first.sufficient && second.sufficient then some w.assessedExemption else none
  return ⟨first,second,count .federalCredit,count .communityTrust,count .publicAgreement,
    w.assessedExemption,supported⟩

structure HousingClaimInputs where
  tribal : Option TribalHousingProject := none
  welfare : Option WelfareHousing := none
  ordinary : Option PrivateRentEvidence := none
  continued : Option PrivateRentEvidence := none
  deriving Repr, FromJson, ToJson

structure HousingClaimResult where
  tribal : Option TribalAssessment
  evidence : Option HousingEvidenceDecision
  deriving Repr, DecidableEq, ToJson

def testHousingClaim (x : HousingClaimInputs) : HousingClaimResult :=
  { tribal := x.tribal.bind tribalAssessment
    evidence := x.welfare.bind (fun z => rentClaimEvidence z x.ordinary x.continued) }

def applyTestHousingClaim (x : HousingClaimInputs) := some (testHousingClaim x)

def tribalParcel (income : Nat) : TribalHousingProject :=
  let units := (List.range 10).map fun n =>
    {ordinaryWelfareUnit (n+1) (if n < 2 then 120000 else if n == 2 then income else 180000) with
      assignedAssessment := if n < 2 then 500000 else if n == 2 then 100000 else 200000}
  {county := "San Francisco", recognizedOperatesAndOwns := true,
   noInurement := true, legallyRestricted := true, units := units,
   assessedValue := 2500000, valuationOfEachPortionConfirmed := true,
   filed := some ⟨2025,2,18⟩, previousGrantSameCountyOwner := true, restrictionDocument := true,
   wholeAndPartIncludingIneligibleUnitsListed := true,
   affidavitCertifiesListsOccupantsAndBothLimits := true, tenantAffidavitsRetained := true,
   benefitsFromLocalAgencyServices := true, verifiedEstimatedCost := 6000, agreedPayment := some 6001,
   ordinaryAnnual270Applicable := true, taxPenaltyInterestOnEligiblePortionCents := some 1100000}

def tribalLessor : HousingClaimInputs := {tribal := some (tribalParcel 156650)}

def lateTribalClaim : HousingClaimInputs :=
  {tribal := some {tribalParcel 156650 with filed := some ⟨2025,2,19⟩}}

def correctedTribalClaim : HousingClaimInputs :=
  {tribal := some {tribalParcel 156650 with
     correction := some ⟨1200000,true,true,true,true,some [(100000,4)]⟩}}

def evidenceOfPrivateHousing : HousingClaimInputs :=
  let x := limitedPrivateOwner 156650
  let entries := (x.units.take 9).map fun u =>
    RentAffidavitEntry.mk u.number u.householdIncome u.statutoryRent u.rent none false
  {welfare := some x, ordinary := some ⟨true,true,true,entries⟩}

def increasedTenantEvidence (withFactor : Bool) : HousingClaimInputs :=
  {welfare := some (incomeLimitedBuilding 274138), continued := some ⟨true,true,true,
    [⟨1,274138,1800,1500,if withFactor then some 6000 else none,false⟩]⟩}

theorem tribal_threshold_and_actual_values :
    (tribalAssessment (tribalParcel 156650)).map (fun t =>
      (t.assessedExemptionBeforeFiling,t.offeredPaymentAuthorized)) = some (1100000,some false) ∧
    (tribalAssessment (tribalParcel 156651)).map (·.assessedExemptionBeforeFiling) = some 0 :=
  by decide +kernel

theorem timely_and_capped_late_claim :
    (testHousingClaim tribalLessor).tribal.map (·.fullAnnualClaim) = some true ∧
    (testHousingClaim lateTribalClaim).tribal.bind (·.retainedTaxCents) = some (25000,1) := by decide +kernel

theorem incorrect_tribal_exemption_reversal :
    (testHousingClaim correctedTribalClaim).tribal.map
      (fun t => (t.escape,t.penaltyOnAssessment,t.interestCents)) =
    some (100000,(10000,1),some (3000,1)) := by decide +kernel

theorem affidavit_for_sole_private_occupancy_ground :
    (testHousingClaim evidenceOfPrivateHousing).evidence.map
      (fun t => (t.annual.unitCount,t.annual.confidential,t.supportedExemption)) =
    some (9,true,some (1000000,1)) := by decide +kernel

theorem continuing_income_requires_rent_basis :
    (testHousingClaim (increasedTenantEvidence true)).evidence.bind (·.supportedExemption) = some (1600000,1) ∧
    (testHousingClaim (increasedTenantEvidence false)).evidence.bind (·.supportedExemption) = none := by decide +kernel

def housingClaim237Rows (x : HousingClaimInputs) : TradeRows :=
  let v := testHousingClaim x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let p := v.tribal

  [[cashProjection v.tribal (fun z => z.assessedExemptionBeforeFiling)],
   [ok (x.tribal.any tribalProjectBasis && p.any (·.passesThirty))],
   [ok (p.any (·.passesThirty)), num (p.map (·.unitsQualified))],
   [ok (x.tribal.any (fun z => designatedTribalOwner z && z.designatedNonprofit))],
   [ok (x.tribal.any (fun z => permittedTribalBeneficiary z))],
   [cashProjection (p.bind (·.maximumPILOT)) (fun n => n), ok (p.any (·.offeredPaymentAuthorized == some true))],
   [ok (x.tribal.any (fun z => supportingDocuments237 z))],
   [ok (x.tribal.any (fun z => recognizesTribe z))],
   [ok (x.tribal.any (fun z => designatedTribalOwner z && recognizesDesignation z))],
   [ok (x.tribal.any (fun z => tribalRestrictionDocument z))],
   [traceIf x.tribal.isSome "Tribal housing exemption"]]

def housingClaim259_13Rows (x : HousingClaimInputs) : TradeRows :=
  let v := testHousingClaim x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let p := v.tribal

  [[day (p.bind (·.annualDeadline)), ok (p.any (·.fullAnnualClaim))],
   [ok (x.tribal.any (fun z => supportingDocuments237 z))],
   [ok (x.tribal.any (fun z => z.wholeAndPartIncludingIneligibleUnitsListed))],
   [ok (x.tribal.any (·.affidavitCertifiesListsOccupantsAndBothLimits)), checkIf (x.tribal.any fun z => !z.tenantAffidavitsRetained) "Retain annual household size and income affidavits"],
   [ok (x.tribal.any (fun z => z.previousGrantSameCountyOwner))],
   [ok (x.tribal.any (fun z => z.legallyRestricted && z.previousGrantSamePropertyRestrictionContinues))],
   [ok (p.any (·.review)), cashProjection p (·.cancelNow)],
   [cashProjection p (·.escape), fractionProjection p (fun t => (t.penaltyOnAssessment.1,t.penaltyOnAssessment.2)), fractionProjection (p.bind (·.interestCents)) (fun r => (r.1,100*r.2))]]

def housingClaim259_14Rows (x : HousingClaimInputs) : TradeRows :=
  let v := testHousingClaim x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let d := v.evidence.map (·.annual)

  [[ok (d.any (·.required)), checkIf (d.any fun z => !z.sufficient) "Supply a complete confidential household affidavit"],
   [ok (d.any (·.listsAll)), num (d.filter (·.required) |>.map (·.unitCount))],
   [ok (d.any (·.anonymous))],
   [ok (d.any (·.incomes))],
   [ok (d.any (·.maxima))],
   [ok (d.any (·.rents))],
   [traceIf (d.any (·.confidential)) "Withhold affidavit from public disclosure"],
   [traceIf (d.any (·.required)) "Qualified property under section 214.17"]]

def housingClaim259_15Rows (x : HousingClaimInputs) : TradeRows :=
  let v := testHousingClaim x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let e := v.evidence.map (·.continued)

  [[num (v.evidence.map (fun z => z.forFederalCredit))],
   [num (v.evidence.map (fun z => z.forLandTrust))],
   [num (v.evidence.map (fun z => z.forAgency))],
   [ok (e.any (·.required)), checkIf (e.any fun z => !z.sufficient) "Complete the continuing tenant affidavit"],
   [ok (e.any (·.listsAll)), num (e.filter (·.required) |>.map (·.unitCount))],
   [ok (e.any (·.anonymous))],
   [traceIf (e.any (·.listsAll)) "Each unit has a name or number"],
   [ok (e.any (·.incomes))],
   [ok (e.any (·.maxima))],
   [ok (e.any (·.rents))],
   [ok (e.any (·.basis))],
   [traceIf (e.any (·.confidential)) "Withhold affidavit from public disclosure"]]

def housingEvidenceCalcRule (k : String) (x : HousingClaimInputs) : Option (Resolution HousingClaimResult) := do
  guard (["CA:237@RTC237.20244982","CA:259.13@RTC259.13.200277516","CA:259.14@RTC259.14.20168363","CA:259.15@RTC259.15.20237342"].contains k)
  let r ← applyTestHousingClaim x
  return .onlyWhen true r r

theorem housingEvidenceCalc_exact (k : String) (x : HousingClaimInputs) (r : HousingClaimResult) :
    resolve (housingEvidenceCalcRule k) x = some r ↔ permits (housingEvidenceCalcRule k) x r :=
  prescribed_effect _ _ _

inductive HousingEvidenceQuestion where
  | housingClaim237 (facts : HousingClaimInputs)
  | housingClaim259_13 (facts : HousingClaimInputs)
  | housingClaim259_14 (facts : HousingClaimInputs)
  | housingClaim259_15 (facts : HousingClaimInputs)
  deriving Repr, ToJson, FromJson

def housingEvidencePlan : HousingEvidenceQuestion → Plan TradeEffect
  | .housingClaim237 x => ⟨"CA:237@RTC237.20244982",housingClaim237Rows x⟩
  | .housingClaim259_13 x => ⟨"CA:259.13@RTC259.13.200277516",housingClaim259_13Rows x⟩
  | .housingClaim259_14 x => ⟨"CA:259.14@RTC259.14.20168363",housingClaim259_14Rows x⟩
  | .housingClaim259_15 x => ⟨"CA:259.15@RTC259.15.20237342",housingClaim259_15Rows x⟩

abbrev housingEvidenceRule := readPlan housingEvidencePlan
theorem housingEvidence_cases (k : String) (x : HousingEvidenceQuestion) (v : Judgments TradeEffect) :
    resolve (housingEvidenceRule k) x = some v ↔ permits (housingEvidenceRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
