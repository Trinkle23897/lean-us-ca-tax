import TaxLaw.TaxOfficialRequests
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw

def municipalRecordRows (src : String) (q : LocalTaxRecords) : Plan Effect :=
  let row := directRow
  let yes := q.cityCountyOrBothTaxOfficial
  let c := q.cost
  let r := localAgencyFacts q
  let d := DataSharing.localDuties r
  let entered := yes && c.executedFormalTaxDataAgreement
  let first := yes && !entered
  let costs := row entered "No state or local cost recovery. Each party bears its own costs for both directions of exchange." ++
    [clause (entered && !c.agreementEachBearsCosts) False (.review "Include the required allocation of costs in the agreement.")]
  let incoming := q.receivedProtectedRecords
  if src == "19551.1" then
    let affidavit := yes && q.affidavitRequestForOtherInformation
    ⟨src,[
      row yes "FTB may allow an agreement with this local tax authority." ++
        row (localReciprocalDisclosure q) "Reciprocal disclosure within the specified limits.",
      row entered "Executed formal exchange agreement with FTB for tax administration.",
      row yes "Apply all taxpayer, field, employee and use limits.",
      row r.officeAndResidentBusinessIncomeAddressOnFile "FTB address in jurisdiction and trade or business income reported.",
      row (yes && r.onlyNameAddressTaxIDOrBusinessCode) "Fields limited to taxpayer name, address, SSN or taxpayer number and business activity code.",
      row yes "Only the local taxing authority's employees may receive or use records under FTB safeguards.",
      row (yes && !q.completedSecurityQuestionnaireBeforeApproval) "Complete the FTB security questionnaire before approval.",
      row (yes && !q.allowsFTBSiteReview) "Allow FTB onsite safeguard review.",
      row (yes && !q.trainingAndSignedStatementsForAllWithAccess) "All personnel with access must complete FTB training and sign confidentiality, security and statutory penalty statements.",
      row (yes && d.notifyIn24AndProvideDetailedReport) "Notify FTB within 24 hours of discovering suspected or actual unauthorized access or disclosure. Detail the incident and parties." ++
        [clause (yes && d.timelyNoticeAndReportSatisfied == some false) False (.review "Check timely notice and detailed report.")],
      row (incoming && !q.recordsUnrecoverableBySpecifiedDeadline) "Destroy all records unreadably and irrecoverably by FTB's deadline.",
      row incoming "Section 19542 applies. Use limited to local tax enforcement or otherwise permitted state or federal purposes.",
      row yes "Section 19542.1 applies.",
      row (first && !municipalPrepaid c) "FTB furnishing barred until all three cost conditions are met.",
      row first "Agreement must require prepayment before any FTB spending of first-year equipment, process development, labor and other costs." ++
        [clause first False (.cents c.firstYearEquipmentProcessLaborAndOtherCents)],
      row first "Require agreement for yearly reimbursement of incurred FTB costs.",
      row first "Require actual first-year payment. Unpaid by the advance-payment deadline." ++
        [clause first False (.cents (c.firstYearEquipmentProcessLaborAndOtherCents-c.paidBeforeFTBIncurredCostsCents))],
      row affidavit "Other information may be requested by affidavit. Give the subject a copy at request time." ++
        row (affidavit && q.subjectRequestsInformation) "Make information received available to the subject.",
      row yes "Other lawful information sources and means remain available.",
      row yes "Preserve personal-information obligations, rights and remedies.",costs]⟩
  else
    let must := d.cityMustSupplyRestrictedAnnualData
    let has := fun f => must && q.collectedByLocalProgram.contains f
    let field := fun f msg => row (has f) msg
    let named := has .entityOrSoleOwner
    let taxID := has .identification
    ⟨src,[
      row must "Submit information annually to FTB from local business tax or license administration.",
      row must "Limit to the listed fields collected in that program.",
      row (named && q.ownershipForm == .businessCorporationPartnershipOrLLC) "Corporate, partnership or LLC business name." ++
        row (named && q.ownershipForm == .soleProprietorship) "Owner's name.",
      field .address "Business mailing address.",
      row (taxID && q.applicableEIN) "Applicable federal employer identification number." ++
        row (taxID && !q.applicableEIN && q.ownerSSNKnown) "Known owner SSN.",
      field .industry "SIC or NAICS code.",field .start "Start date.",field .cease "Cessation date.",
      field .accountOrLicense "Local account or license number.",field .ownership "Ownership type.",
      row (must && !q.prescribedMachineReadableDelivery) "Use magnetic media, secure electronic transfer or other prescribed machine-readable form.",
      row must "Cities begin as soon as economically feasible, by December 31, 2009. Follow the regulated annual time and form.",
      row true "Local data sent to FTB is subject to section 19542." ++
        row q.stateProposesUseBeyondEnforcementOrOtherAuthority "Other use barred.",
      costs,row (entered && q.boardPerformance == .failedForOtherReason)
        "Reciprocal nonperformance unrelated to confidentiality excuses the local reporting duty."]⟩
theorem prepayment_and_waiver :
    !municipalPrepaid ⟨false,false,true,true,9500,9499⟩ ∧ municipalPrepaid ⟨false,false,true,true,9500,9500⟩ ∧
      !municipalPrepaid localTaxDataCase.cost ∧ localReciprocalDisclosure localTaxDataCase := by decide +kernel
end TaxLaw.StateProcedureLaw
