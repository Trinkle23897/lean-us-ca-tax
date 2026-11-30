import TaxLaw.SubpoenaSoftware
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw
def softwareDemandRows (src : String) (q : SoftwareProceeding) : Plan Effect :=
  let row := directRow
  let x := q.source
  let issued := x.subpoena.getD q.decisionDay
  let s := sourceDemandCriteria x issued
  let use := appliesSoftwareSubpoena x issued && currentSoftware q && issued.stamp ≤ q.decisionDay.stamp
  let demand := use && s.requestedTaxRelatedSource
  let presumed := demand && Examination.presumed s
  let core := [
    row (demand && sourceBarOn x issued) "No subpoena or enforcement action to produce or analyze this tax source code." ++
      [clause (!issued.valid || !q.decisionDay.valid || issued.stamp > q.decisionDay.stamp) False
        (.review "Check decision and subpoena dates.")],
    row (softwareInCustody q) "Subdivision (c) safeguards apply to software and related material furnished under this part.",
    row (demand && Examination.identifiedAndNeeded s) "Exception for this identified portion, item or component only.",
    row (demand && s.booksAndExecutableEitherInsufficient) "Neither alternative reasonably establishes correctness.",
    row (demand && !x.canReasonablyVerifyFromBooks) "Books, papers, records and other data insufficient.",
    row (demand && !x.canReasonablyVerifyFromExecutableAndData) "Executable, modifications, data and output insufficient.",
    row (demand && s.identifiedPartWithSpecificity) "FTB identified the needed component with reasonable specificity.",
    row (demand && s.needFoundToOutweighUnauthorizedDisclosureRisk) "FTB found need outweighs trade-secret disclosure risk.",
    row (demand && Examination.independentException s) "Independent exception to the source subpoena restriction.",
    row (demand && s.specifiedOffenseInquiry) "Inquiry into a covered enforcement or administration offense.",
    row (demand && s.developedOrAcquiredForTaxpayerOrRelatedInternalUse) "Developed or acquired primarily for taxpayer or related person's internal use.",
    row (demand && s.specifiedOwnerCommunications) "Owner communications with taxpayer or related person.",
    row (demand && s.requiredByAnotherCoveredProvision) "Another covered provision requires availability.",
    row presumed "Treat alternative evidence and identification requirements as met. Risk determination still required.",
    row (demand && s.foundInfeasibleWithoutExecutableAndData) "Verification infeasible without executable and associated data.",
    row (demand && s.formalRequestsToTaxpayerAndOwner) "Both formal requests made." ++
      [clause (demand && s.formalRequestsToTaxpayerAndOwner &&
        x.formalRequestForCodeAndDataToTaxpayer != x.formalRequestForExecutableToOwner) False
        (.review "Verify the 180-day clock for separate requests. This calculation uses the later date.")],
    row (demand && s.formalRequestsToTaxpayerAndOwner && s.daysSinceRequests > 180 && !s.suppliedWithin180)
      "No complete provision within 180 days.",
    row (use && q.enforcementUnderSubdivisionB && q.partyRequestedHearing) "Court must hold a hearing on compliance.",
    row (use && q.courtProceedingToEnforceSoftwareSubpoena) "Court may receive evidence and order confidentiality protections including sealing."]
  let c := q.access
  let held := softwareInCustody q && c.heldInTaxpayerExamination
  let source := softwareSource x.item
  let ended := held && c.periodEnded
  let outside := held && c.nonStatePersonnelWithAccess
  let compliance := fun (b cnd : Bool) (msg : String) =>
    row b msg ++ [clause (b && !cnd) False (Effect.review "Required safeguard remains outstanding.")]
  let protections := [
    row held "All examination safeguards supplement any court orders." ++
      row (held && softwareCustodySatisfied q) "The specified operational safeguards are satisfied.",
    compliance held c.approvedUseForThisExaminationProtestAppealCourtOrOffense
      "Use only for this taxpayer's examination, protest or appeal, judicial proceedings and appeals, or covered offense inquiry.",
    compliance held c.accessNamesGivenInAdvanceInWritingToBoth "In advance, give the taxpayer and owner a written list of all with access.",
    compliance held (c.secured && (!source || !c.removedFromOwner || c.ownerPermissionOrCourtOrder))
      "Keep secure. Source code must stay on the owner's premises unless the owner permits or a court orders removal.",
    compliance (held && source && !c.removedFromOwner) c.ownerEquipmentForRequiredOnsiteAnalysis
      "Owner must provide equipment and material necessary for required onsite analysis.",
    compliance held c.copiesNecessaryNumberedAndCertified
      "Copy only for necessary analysis, number each copy and certify in writing against other copies.",
    row ended "The authorized use period has ended. Both return and certification requirements apply.",
    compliance ended c.itemsReturnedStorageDeleted "Return software and all copies to the supplier. Permanently delete copies in mass storage.",
    compliance ended c.perjuryCertificatesFromAllWithAccess "Obtain written certifications under penalty of perjury from all with access of return and absence of copies.",
    compliance held (!c.decompiledOrDisassembled) "Decompilation and disassembly prohibited.",
    compliance outside c.suppliedWrittenNondisclosureAndTwoYearNondevelopmentAgreement
      "Give taxpayer and owner the written agreement with every outside person given access.",
    row outside "Limit disclosure by agreement to section 19542 tax administration recipients.",
    row outside "Prohibit development of similar-purpose software for two years by agreement.",
    row (ownerAgreementParty q) "Each interest owner is a party to the agreement.",
    row held "Treat as return information under section 19542."]
  let item := fun (m : SoftwareComponent) msg => row (x.item == m) msg
  ⟨src,core ++ protections ++ [
    row (currentSoftware q) "Use statutory software definitions.",
    row (source || executableProgram x.item) "Software includes source and executable code.",
    row source "Source code includes these materials.",
    item .trainedReadableNonExecutableProgram "Programmer-written, comprehensible to trained readers and not directly executable.",
    item .designDocumentation "Programmer notes, designs and related documents.",
    item .customerCommunications "Related customer communications.",
    row (executableProgram x.item) "Executable code includes both categories.",
    item .machineExecutable "Object, machine or other directly executable code.",
    item .userManual "Related user manual.",
    row true "Owner includes the developer.",
    row true "Related persons under IRC section 267 or 707(b).",
    row s.requestedTaxRelatedSource "Source for accounting, tax return preparation or compliance, or tax planning.",
    row x.ftbInternalUse "Sections 19504.5 and 19542.3 exclude FTB internal-use software.",
    row use "Subpoenas after October 10, 1999 are covered." ++
      row (softwareInCustody q && q.acquired.any (fun d => d.stamp ≤ 19991010))
        "After the 90th day, safeguards extend to earlier acquisitions except the owner-as-party requirement."]⟩
end TaxLaw.StateProcedureLaw
