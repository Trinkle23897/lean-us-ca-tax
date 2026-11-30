import TaxLaw.TaxEquityLedger
import TaxLaw.JurisdictionExchange

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)

-- One pair of agencies in a tax-rate area. The annual negotiated transfer
-- changes the section 96.5 factor, not the preexisting supplemental roll.
structure AreaRevenueTransfer where
  donor : Allot.Position
  otherAgency : Allot.Position
  baseTransfer : Nat
  growthTransferPPM : Nat
  annualIncrement : Int
  deriving Repr, ToJson, FromJson

def shiftPosition (s : Allot.Position) (base : Int) (ppm : Nat) :=
  {s with territorialChangeAndOtherAdjustment := s.territorialChangeAndOtherAdjustment + base,
          adjustedGrowthPPM := ppm}

def newDonor (q : AreaRevenueTransfer) :=
  shiftPosition q.donor (-(q.baseTransfer : Int)) (q.donor.adjustedGrowthPPM-q.growthTransferPPM)

def newRecipient (q : AreaRevenueTransfer) :=
  shiftPosition q.otherAgency q.baseTransfer (q.otherAgency.adjustedGrowthPPM+q.growthTransferPPM)

def transferableInArea (q : AreaRevenueTransfer) :=
  (q.baseTransfer : Int) <= Allot.carried q.donor &&
    q.growthTransferPPM <= q.donor.adjustedGrowthPPM &&
    q.otherAgency.adjustedGrowthPPM + q.donor.adjustedGrowthPPM <= 1000000 &&
    (q.growthTransferPPM == 0 || (q.donor.mapFiled && q.otherAgency.mapFiled))

def transferPositions (authorized : Bool) (q : AreaRevenueTransfer) : Finding :=
  let eligible := authorized && transferableInArea q
  let donor := newDonor q
  let recipient := newRecipient q
  reviewIf (authorized && !eligible) "Verify available base and filed boundaries and shares." ++
    instructionIf eligible "Donor and recipient carried bases, followed by projected amounts including their new increment shares." ++
    balanceIf eligible (Allot.carried donor) ++ balanceIf eligible (Allot.carried recipient) ++
    balanceIf eligible (Allot.projected donor q.annualIncrement) ++
    balanceIf eligible (Allot.projected recipient q.annualIncrement)

def agencyMove (initial : Nat) : AreaRevenueTransfer :=
  ⟨⟨42000,2000,0,300000,true⟩,⟨11200,1200,0,100000,true⟩,initial,50000,24000⟩

theorem exchanged_prior_revenues_balance (x : AreaRevenueTransfer) :
    Allot.carried (newDonor x) + Allot.carried (newRecipient x) =
      Allot.carried x.donor + Allot.carried x.otherAgency := by
  simp only [newDonor, newRecipient, shiftPosition, Allot.carried]
  omega

theorem exchange_shares_balance (x : AreaRevenueTransfer)
    (h : x.growthTransferPPM <= x.donor.adjustedGrowthPPM) :
    (newDonor x).adjustedGrowthPPM + (newRecipient x).adjustedGrowthPPM =
      x.donor.adjustedGrowthPPM + x.otherAgency.adjustedGrowthPPM := by
  simp only [newDonor, newRecipient, shiftPosition]
  omega

structure NewDistrictService where
  firstDistrictServiceInArea : Bool
  allAreaPayeesJoined : Bool
  providerApproved : Bool
  negotiatesItself : Bool
  silentOtherDistrict : Bool
  supervisorsResolvedSilentShare : Bool
  deriving Repr, ToJson, FromJson

def newDistrictConditions (x : NewDistrictService) (q : AreaRevenueTransfer) :=
  x.allAreaPayeesJoined && x.providerApproved && q.baseTransfer == 0 &&
    (!x.silentOtherDistrict || x.supervisorsResolvedSilentShare)

def serviceSupplement (facts : NewDistrictService × AreaRevenueTransfer) : List Finding :=
  let (s,x) := facts
  let applies := s.firstDistrictServiceInArea
  let valid := applies && transferableInArea x && newDistrictConditions s x
  let rule := instructionIf applies
  [rule "Special district brings services previously unavailable from any local agency in the territory.",
   rule "District and all recipients for the area are affected parties." ++ reviewIf (applies && !s.allAreaPayeesJoined) "Identify omitted recipients.",
   signedShare valid (x.annualIncrement*x.growthTransferPPM) 1000000 ++ instructionIf (applies && x.baseTransfer > 0) "Prohibited prior-base shift. Only participating agencies' area increment may be exchanged.",
   instructionIf (applies && s.negotiatesItself) "Special district chooses to represent itself.",
   instructionIf (applies && s.silentOtherDistrict) "County supervisors determine share of another special district failing to resolve." ++ instructionIf (applies && !s.providerApproved) "Board fallback cannot replace the district providing the new service.",
   rule "Apply consistent rules in section 99(a) through (d) and (j). Preserve subdivisions (e) through (i)."]

def districtParticipation : NewDistrictService := ⟨true,true,true,true,true,true⟩

structure AgencyResolution where
  area : AreaRevenueTransfer
  criteria : Allot.Swap
  hearingAndPublishedNoticeBeforeResolutions : Bool
  transferringBoardResolved : Bool
  countyOrCityNotified : Bool
  approvalByResolution : Bool
  approvalSentToAuditor : Bool
  fundsDeterminedAvailable : Bool
  existingServicesPreserved : Bool
  lawfulFireTransfer : Bool
  supervisorsApproveFire : Bool
  memberCouncilsApproving : Nat
  memberCities : Nat
  fireProviderApproved : Bool
  affectedCity : Bool
  affectedCityNotified : Bool
  councilApprovedBeforeNoticeToAuditor : Bool
  deriving Repr, ToJson, FromJson

def effectiveTransferCriteria (x : AgencyResolution) :=
  {x.criteria with
    hearingsNoticesResolutionsConcurrenceAndNotification :=
      x.hearingAndPublishedNoticeBeforeResolutions && x.transferringBoardResolved &&
        x.countyOrCityNotified && x.approvalByResolution && x.approvalSentToAuditor
    fundsAvailableNoServiceLoss := x.fundsDeterminedAvailable && x.existingServicesPreserved
    lawfulApprovedSupervisorsMajorityAndAgency := x.lawfulFireTransfer && x.supervisorsApproveFire &&
      2*x.memberCouncilsApproving > x.memberCities && x.memberCouncilsApproving <= x.memberCities &&
      x.fireProviderApproved}

def transferRatioTest (applies : Bool) (s : Allot.Swap) : Finding :=
  ratioIf applies s.licensesChargesFeesAssessmentsBefore s.transferorServicesBefore ++
    ratioIf applies s.licensesChargesFeesAssessmentsAfter s.transferorServicesAfter ++
    reviewIf (applies && (s.transferorServicesBefore == 0 || s.transferorServicesAfter == 0)) "Resolve missing service denominator." ++
    instructionIf (applies && !Allot.ratioOK s) "Ratio test prevents transfer."

def generalTaxTransfer (x : AgencyResolution) : List Finding :=
  let s := effectiveTransferCriteria x
  let applies := s.year >= 1985 && s.coveredPartiesAndTerritory
  let approved := Allot.transferApproved s
  let rule := instructionIf applies
  [rule "Adjust prior allocations and applicable annual increment of affected agencies.",
   rule "Local agency may transfer a share within the same tax-rate areas by resolution and notify supervisors or city council.",
   rule "Concurring supervisors or city council notify auditor by resolution.",
   transferPositions approved x.area,
   rule "Every approving or adopting local agency must hold public hearing after publication in each affected agency under Government Code 6061.",
   instructionIf (applies && !approved) "Withhold transfer pending mandatory conditions and authorization.",
   instructionIf (applies && !x.fundsDeterminedAvailable) "Transferor must determine availability.",
   transferRatioTest applies s,
   instructionIf (applies && !x.existingServicesPreserved) "Impairment of existing services bars transfer.",
   instructionIf (applies && !s.noSchoolDecrease) "School revenue loss bars transfer.",
   countIf (applies && s.structuralFireSubjectTo6503_1) (x.memberCities/2+1) ++ instructionIf (applies && s.structuralFireSubjectTo6503_1) "Need lawful transfer, supervisors, majority of member city councils and fire protection recipient."]

def sanitationAuthorized (x : AgencyResolution) :=
  let s := effectiveTransferCriteria x
  s.year >= 1986 && s.venturaRegionalSanitation && s.coveredPartiesAndTerritory &&
    s.hearingsNoticesResolutionsConcurrenceAndNotification && Allot.ratioOK s &&
    (!x.affectedCity || (x.affectedCityNotified && x.councilApprovedBeforeNoticeToAuditor))

def sanitationExchange (x : AgencyResolution) : List Finding :=
  let s := effectiveTransferCriteria x
  let applies := s.year >= 1986 && s.venturaRegionalSanitation && s.coveredPartiesAndTerritory
  let rule := instructionIf applies
  [rule "Adjust prior shares and applicable increment of affected agencies.",
   rule "Resolve exchange within common tax-rate areas and notify county supervisors.",
   instructionIf (applies && x.affectedCity) "Also notify affected city.",
   rule "County approval by resolution. Secure affected city council resolution before county notification to auditor.",
   transferPositions (sanitationAuthorized x) x.area,
   rule "Transferring board holds public hearing after notice under Government Code 6061 in its area.",
   transferRatioTest applies s,
   instructionIf (!s.venturaRegionalSanitation) "Outside Ventura Regional Sanitation District exchanges."]

def agencyTransfer (votes : Nat) : AgencyResolution :=
  ⟨agencyMove 2000,⟨2025,true,true,200000,180000,100000,90000,true,true,true,true,false⟩,
    true,true,true,true,true,true,true,true,true,votes,6,true,true,true,true⟩

def sanitationVote (approved : Bool) : AgencyResolution :=
  let x := agencyTransfer 4
  {x with criteria := {x.criteria with structuralFireSubjectTo6503_1 := false, venturaRegionalSanitation := true},
          councilApprovedBeforeNoticeToAuditor := approved}

theorem majority_required_even_with_charges_unchanged :
    Allot.transferApproved (effectiveTransferCriteria (agencyTransfer 3)) = false ∧
    Allot.transferApproved (effectiveTransferCriteria (agencyTransfer 4)) = true ∧
    sanitationAuthorized (sanitationVote false) = false := by decide +kernel

theorem new_service_cannot_shift_old_base :
    newDistrictConditions districtParticipation (agencyMove 0) = true ∧
    newDistrictConditions districtParticipation (agencyMove 1) = false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
