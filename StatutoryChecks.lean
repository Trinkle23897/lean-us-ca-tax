import Registered
import TaxLaw.StatutoryCases
import TaxLaw.StatutoryProof
namespace StatutoryChecks
open TaxLaw.StatutoryCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

@[noinline] private def readBack (s : Site) (x : s.rule.Facts)
    (y : Outcome s.rule.Effect) : Lean.Json × Lean.Json :=
  (s.input x, s.rule.encodeResult y)

namespace «CA:10701@RTC10701.194140»
def site := TaxLaw.StatutoryCases.«CA:10701@RTC10701.194140»
theorem version : site.anchor = { key := "CA:10701@RTC10701.194140", digest := "12a8f08bfcd89801e456d6fa19e8f4e995516b7e1bf5e5a9a8377a2f57fd82e7" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 5", designation := "Vehicle License Fee Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:10701@RTC10701.194140»
theorem «CA:10701@RTC10701.194140» : Checked TaxLaw.StatutoryCases.«CA:10701@RTC10701.194140» Registered.positions38 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:10701@RTC10701.194140».rule.agrees⟩

namespace «CA:11201@RTC11201.19781209»
def site := TaxLaw.StatutoryCases.«CA:11201@RTC11201.19781209»
theorem version : site.anchor = { key := "CA:11201@RTC11201.19781209", digest := "765f3c5c6f98117cbfd00e88b0e34df83a265b92229eecb8904b1b4ca5dc34f1" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 6", designation := "Private Railroad Car Tax Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:11201@RTC11201.19781209»
theorem «CA:11201@RTC11201.19781209» : Checked TaxLaw.StatutoryCases.«CA:11201@RTC11201.19781209» Registered.positions151 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:11201@RTC11201.19781209».rule.agrees⟩

namespace «CA:11472@RTC11472.19986958»
def site := TaxLaw.StatutoryCases.«CA:11472@RTC11472.19986958»
theorem version : site.anchor = { key := "CA:11472@RTC11472.19986958", digest := "19450f500fb2a24c585deb8fa11db9ebd214b31caf10a553bc77c3b86e3f1ae8" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.privateRail, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.collectDelinquency, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralMustProsecuteCivilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:11472@RTC11472.19986958»
theorem «CA:11472@RTC11472.19986958» : Checked TaxLaw.StatutoryCases.«CA:11472@RTC11472.19986958» Registered.positions212 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:11472@RTC11472.19986958».rule.agrees⟩

namespace «CA:11473@RTC11473.19986959»
def site := TaxLaw.StatutoryCases.«CA:11473@RTC11473.19986959»
theorem version : site.anchor = { key := "CA:11473@RTC11473.19986959", digest := "9f9aab83eeb86f4bc890ada9ad91480a5b6162d6df29cc054adaa31118f79aee" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.privateRail, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.collectDelinquency, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.mayAttachUnderCCPTitle6point5Chapter5Without485010Showing)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:11473@RTC11473.19986959»
theorem «CA:11473@RTC11473.19986959» : Checked TaxLaw.StatutoryCases.«CA:11473@RTC11473.19986959» Registered.positions213 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:11473@RTC11473.19986959».rule.agrees⟩

namespace «CA:11554@RTC11554.194141»
def site := TaxLaw.StatutoryCases.«CA:11554@RTC11554.194141»
theorem version : site.anchor = { key := "CA:11554@RTC11554.194141", digest := "89847be5b6e5cd30b9693d5a5ba944c9391b9d872cec08e5317e5d17c6148128" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.privateRail, kind := TaxLaw.CheckCalifornia.RequestKind.taxRefund, inWriting := true, identifiesSpecificGrounds := true, signature := TaxLaw.CheckCalifornia.Signature.claimant, classMembers := [] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ClaimForm.meetsThisSectionsForm)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:11554@RTC11554.194141»
theorem «CA:11554@RTC11554.194141» : Checked TaxLaw.StatutoryCases.«CA:11554@RTC11554.194141» Registered.positions246 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:11554@RTC11554.194141».rule.agrees⟩

namespace «CA:11571@RTC11571.194141»
def site := TaxLaw.StatutoryCases.«CA:11571@RTC11571.194141»
theorem version : site.anchor = { key := "CA:11571@RTC11571.194141", digest := "67f5b3cb3aff0027d44fbdb8f56bdce0859aca5ed9801c0301c837d69ac082b2" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.privateRail, defendant := TaxLaw.CheckCalifornia.ProcessDefendant.state, conduct := TaxLaw.CheckCalifornia.Restraint.collectTax, agencyDeterminedTax := true, collectingPropertyTaxInBankruptcy := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { thisSectionForbidsIssuingRestraint := true, countyMayRequestReasonableAttorneyFees := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:11571@RTC11571.194141»
theorem «CA:11571@RTC11571.194141» : Checked TaxLaw.StatutoryCases.«CA:11571@RTC11571.194141» Registered.positions250 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:11571@RTC11571.194141».rule.agrees⟩

namespace «CA:11575@RTC11575.194141»
def site := TaxLaw.StatutoryCases.«CA:11575@RTC11575.194141»
theorem version : site.anchor = { key := "CA:11575@RTC11575.194141", digest := "8ee4c26acb71d1dbb620bb447c58fa9e1c821f609f77ce183509f4b31e2e4e8c" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.privateRail, judgmentForPlaintiff := true, judgmentAgainstFTB := false, rtcCauseOfAction := 0, awardedCents := 10000, status := TaxLaw.CheckCalifornia.TaxpayerStatus.normal, balances := [{ account := TaxLaw.CheckCalifornia.Account.privateRail, category := TaxLaw.CheckCalifornia.DebtKind.otherTax, dueCents := 2000, payable := true }, { account := TaxLaw.CheckCalifornia.Account.privateRail, category := TaxLaw.CheckCalifornia.DebtKind.interest, dueCents := 200, payable := true }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { creditFirstCents := 2200, refundBalanceCents := 7800, refundTo := TaxLaw.CheckCalifornia.TaxRecipient.plaintiff, thisSectionRequiresTreasurerOnControllerWarrant := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:11575@RTC11575.194141»
theorem «CA:11575@RTC11575.194141» : Checked TaxLaw.StatutoryCases.«CA:11575@RTC11575.194141» Registered.positions255 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:11575@RTC11575.194141».rule.agrees⟩

namespace «CA:11577@RTC11577.1945501»
def site := TaxLaw.StatutoryCases.«CA:11577@RTC11577.1945501»
theorem version : site.anchor = { key := "CA:11577@RTC11577.1945501", digest := "79abe61b41e094ba7794477bbce11bd4c250d582300fb6d346d50bde67216d80" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.privateRail, defendant := TaxLaw.CheckCalifornia.DefendantAuthority.taxAgency, recoveryOfPaidItem := some (TaxLaw.CheckCalifornia.PaidItem.tax), rtcCauseOfAction := 0, payerId := 1, broughtById := 2, inNameOfId := 2, assignments := [{ assigneeId := 2, acquiredUnderlyingBusiness := false, succeededToInterestByAcquisition := false }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { assigneeBar := true, separateOtherPayerBar := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:11577@RTC11577.1945501»
theorem «CA:11577@RTC11577.1945501» : Checked TaxLaw.StatutoryCases.«CA:11577@RTC11577.1945501» Registered.positions257 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:11577@RTC11577.1945501».rule.agrees⟩

namespace «CA:11901@RTC11901.196817»
def site := TaxLaw.StatutoryCases.«CA:11901@RTC11901.196817»
theorem version : site.anchor = { key := "CA:11901@RTC11901.196817", digest := "3f66fe42c331cd4c7c7984de4e9f80bee873a13164b8c06cec8170e723b7b260" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC §11901 (this act)", designation := "Documentary Transfer Tax Act" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:11901@RTC11901.196817»
theorem «CA:11901@RTC11901.196817» : Checked TaxLaw.StatutoryCases.«CA:11901@RTC11901.196817» Registered.positions278 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:11901@RTC11901.196817».rule.agrees⟩

namespace «CA:12428@RTC12428.20133367»
def site := TaxLaw.StatutoryCases.«CA:12428@RTC12428.20133367»
theorem version : site.anchor = { key := "CA:12428@RTC12428.20133367", digest := "06601220735e96639cb7ecf494d6868342cf22ee3493036b7528a528c22d5dba" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.insurance, source := TaxLaw.CheckCalifornia.AssessmentSource.insuranceRTC 12424, role := TaxLaw.CheckCalifornia.NoticeParty.insurer, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.PetitionDisposition.rightToPetition 132 true true)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:12428@RTC12428.20133367»
theorem «CA:12428@RTC12428.20133367» : Checked TaxLaw.StatutoryCases.«CA:12428@RTC12428.20133367» Registered.positions381 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:12428@RTC12428.20133367».rule.agrees⟩

namespace «CA:12429@RTC12429.20133370»
def site := TaxLaw.StatutoryCases.«CA:12429@RTC12429.20133370»
theorem version : site.anchor = { key := "CA:12429@RTC12429.20133370", digest := "2526feb1cb63f59d5594cc60e887266e1e2f974f7636f1cf1fca7a51f18cf6d6" } := rfl
def input : site.rule.Facts := { request := { account := TaxLaw.CheckCalifornia.Account.insurance, source := TaxLaw.CheckCalifornia.AssessmentSource.insuranceRTC 12424, role := TaxLaw.CheckCalifornia.NoticeParty.insurer, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }, noticeIssuedDay := 100, filedDay := 132, oralHearingRequestedInPetition := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustReconsider := true, grantOralHearingWithTimeAndPlaceNoticeDays := some 20, evidenceAndArgumentBeforeBoardOrRepresentative := true, notifyCommissionerToo := true, expresslyWritten := false, noticeMethodUnderRTC := none, mayContinueIfNecessary := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:12429@RTC12429.20133370»
theorem «CA:12429@RTC12429.20133370» : Checked TaxLaw.StatutoryCases.«CA:12429@RTC12429.20133370» Registered.positions382 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:12429@RTC12429.20133370».rule.agrees⟩

namespace «CA:12431@RTC12431.20133373»
def site := TaxLaw.StatutoryCases.«CA:12431@RTC12431.20133373»
theorem version : site.anchor = { key := "CA:12431@RTC12431.20133373", digest := "c86e7ef4fc1e9bbd9e13252274941626818537760609b4ab2db98367952c5437" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.insurance, orderOrDecisionOnRedetermination := true, insuranceDeficiencyAssessment := true, addressedToPetitioner := true, recipient := TaxLaw.CheckCalifornia.NoticeParty.insurer, notice := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 100 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { statutoryFinalityDay := 130, thisSectionMakesResultingAssessmentPayableThen := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:12431@RTC12431.20133373»
theorem «CA:12431@RTC12431.20133373» : Checked TaxLaw.StatutoryCases.«CA:12431@RTC12431.20133373» Registered.positions384 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:12431@RTC12431.20133373».rule.agrees⟩

namespace «CA:12434@RTC12434.20133379»
def site := TaxLaw.StatutoryCases.«CA:12434@RTC12434.20133379»
theorem version : site.anchor = { key := "CA:12434@RTC12434.20133379", digest := "a0f0a554e6c7f5500acadbfa192c72c7ff69570b4e95ad99a382d4073d6da20e" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.insurance, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.insuranceAssessmentArticle, recipient := TaxLaw.CheckCalifornia.NoticeParty.insurer, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:12434@RTC12434.20133379»
theorem «CA:12434@RTC12434.20133379» : Checked TaxLaw.StatutoryCases.«CA:12434@RTC12434.20133379» Registered.positions387 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:12434@RTC12434.20133379».rule.agrees⟩

namespace «CA:12633@RTC12633.1961740»
def site := TaxLaw.StatutoryCases.«CA:12633@RTC12633.1961740»
theorem version : site.anchor = { key := "CA:12633@RTC12633.1961740", digest := "85851c26347321e542e7da62cfa3e294f1fa78c737ab0aab486226139854cf6f" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.insurance, determinationOrAssessmentMade := true, commissionerProposalSection := some 12423, deficiencyComponentsCents := [(1, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := true, intentToDefraud := true, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }), (9999, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false })], firstSalesAudit := false, evidenceExcludesGoodFaithReasonableReportingBelief := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { hundredthsOfCent := 100000, expresslyCumulative := false, regulation1703GenerallyOmitOnFirstAudit := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:12633@RTC12633.1961740»
theorem «CA:12633@RTC12633.1961740» : Checked TaxLaw.StatutoryCases.«CA:12633@RTC12633.1961740» Registered.positions407 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:12633@RTC12633.1961740».rule.agrees⟩

namespace «CA:12634@RTC12634.1961740»
def site := TaxLaw.StatutoryCases.«CA:12634@RTC12634.1961740»
theorem version : site.anchor = { key := "CA:12634@RTC12634.1961740", digest := "da114e654253f8ea1fc8c57367f35a618cb6144caa7b9ce4fb375429713aae72" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.insurance, determinationOrAssessmentMade := true, commissionerProposalSection := some 12422, deficiencyComponentsCents := [(1, { negligentOrNeglectful := true, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }), (9999, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false })], firstSalesAudit := false, evidenceExcludesGoodFaithReasonableReportingBelief := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { hundredthsOfCent := 100000, expresslyCumulative := false, regulation1703GenerallyOmitOnFirstAudit := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:12634@RTC12634.1961740»
theorem «CA:12634@RTC12634.1961740» : Checked TaxLaw.StatutoryCases.«CA:12634@RTC12634.1961740» Registered.positions408 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:12634@RTC12634.1961740».rule.agrees⟩

namespace «CA:12635@RTC12635.1961740»
def site := TaxLaw.StatutoryCases.«CA:12635@RTC12635.1961740»
theorem version : site.anchor = { key := "CA:12635@RTC12635.1961740", digest := "b64984fef65d78dd80d42e93ae47e66f27fd7eeade93495db87fb747053358c6" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.insurance, determinationOrAssessmentMade := true, commissionerProposalSection := some 12422, deficiencyComponentsCents := [(1, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := true, intentToDefraud := true, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }), (9999, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false })], firstSalesAudit := false, evidenceExcludesGoodFaithReasonableReportingBelief := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { hundredthsOfCent := 250000, expresslyCumulative := true, regulation1703GenerallyOmitOnFirstAudit := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:12635@RTC12635.1961740»
theorem «CA:12635@RTC12635.1961740» : Checked TaxLaw.StatutoryCases.«CA:12635@RTC12635.1961740» Registered.positions409 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:12635@RTC12635.1961740».rule.agrees⟩

namespace «CA:12677@RTC12677.1941113»
def site := TaxLaw.StatutoryCases.«CA:12677@RTC12677.1941113»
theorem version : site.anchor = { key := "CA:12677@RTC12677.1941113", digest := "0eb3833e2564e326bf5c3c03f4f2ce320ba0ff2e9930b75c4689a36a17843725" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.insurance, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.collectDelinquency, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.civilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:12677@RTC12677.1941113»
theorem «CA:12677@RTC12677.1941113» : Checked TaxLaw.StatutoryCases.«CA:12677@RTC12677.1941113» Registered.positions414 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:12677@RTC12677.1941113».rule.agrees⟩

namespace «CA:12678@RTC12678.1941113»
def site := TaxLaw.StatutoryCases.«CA:12678@RTC12678.1941113»
theorem version : site.anchor = { key := "CA:12678@RTC12678.1941113", digest := "8a151196115ef808d62c56040fd774e90ecb4ed42b7b155f85b9fde72623d8a6" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.insurance, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.collectDelinquency, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralMustProsecute)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:12678@RTC12678.1941113»
theorem «CA:12678@RTC12678.1941113» : Checked TaxLaw.StatutoryCases.«CA:12678@RTC12678.1941113» Registered.positions415 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:12678@RTC12678.1941113».rule.agrees⟩

namespace «CA:12680@RTC12680.19741516»
def site := TaxLaw.StatutoryCases.«CA:12680@RTC12680.19741516»
theorem version : site.anchor = { key := "CA:12680@RTC12680.19741516", digest := "6700e0cef5452a3e55b173e2c9d70a24bec2268f87622e2179feee778db411c2" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.insurance, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.collectDelinquency, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.mayAttachUnderCCPTitle6point5Chapter5Without485010Showing)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:12680@RTC12680.19741516»
theorem «CA:12680@RTC12680.19741516» : Checked TaxLaw.StatutoryCases.«CA:12680@RTC12680.19741516» Registered.positions417 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:12680@RTC12680.19741516».rule.agrees⟩

namespace «CA:12979@RTC12979.1961740»
def site := TaxLaw.StatutoryCases.«CA:12979@RTC12979.1961740»
theorem version : site.anchor = { key := "CA:12979@RTC12979.1961740", digest := "955996cd702281d1cc4fddf7061398b6c11a52bbb5b6454ed012b16ec579c7fc" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.insurance, kind := TaxLaw.CheckCalifornia.RequestKind.taxRefund, inWriting := true, identifiesSpecificGrounds := true, signature := TaxLaw.CheckCalifornia.Signature.claimant, classMembers := [] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ClaimForm.meetsThisSectionsForm)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:12979@RTC12979.1961740»
theorem «CA:12979@RTC12979.1961740» : Checked TaxLaw.StatutoryCases.«CA:12979@RTC12979.1961740» Registered.positions433 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:12979@RTC12979.1961740».rule.agrees⟩

namespace «CA:12984@RTC12984.201333127»
def site := TaxLaw.StatutoryCases.«CA:12984@RTC12984.201333127»
theorem version : site.anchor = { key := "CA:12984@RTC12984.201333127", digest := "ab6f6e66573250962a6be054a2c2d9473cc9b1a1a0b793d5f39cdb72487c41a4" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.insurance, overpaidCents := 2100, insurerOrSurplusLineBroker := true, agencyFoundIntentional := false, agencyFoundCareless := false, agencyFoundOutsideBonaFideOrderlyDischargeOfReasonablySupposedLiability := false, filedRefundClaim := true, claimantRequestedDeferral := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { allInterestOnOverpaymentForbidden := false, mayConditionDeferralOnWaiverLimitedToRequestedPeriod := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:12984@RTC12984.201333127»
theorem «CA:12984@RTC12984.201333127» : Checked TaxLaw.StatutoryCases.«CA:12984@RTC12984.201333127» Registered.positions440 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:12984@RTC12984.201333127».rule.agrees⟩

namespace «CA:13101@RTC13101.1961740»
def site := TaxLaw.StatutoryCases.«CA:13101@RTC13101.1961740»
theorem version : site.anchor = { key := "CA:13101@RTC13101.1961740", digest := "20d88db664c35b64b75a5b21a930a9a1309bfb112d1d341f99145df89e313bf0" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.insurance, defendant := TaxLaw.CheckCalifornia.ProcessDefendant.state, conduct := TaxLaw.CheckCalifornia.Restraint.collectTax, agencyDeterminedTax := true, collectingPropertyTaxInBankruptcy := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { thisSectionForbidsIssuingRestraint := true, countyMayRequestReasonableAttorneyFees := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:13101@RTC13101.1961740»
theorem «CA:13101@RTC13101.1961740» : Checked TaxLaw.StatutoryCases.«CA:13101@RTC13101.1961740» Registered.positions444 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:13101@RTC13101.1961740».rule.agrees⟩

namespace «CA:13106@RTC13106.1961740»
def site := TaxLaw.StatutoryCases.«CA:13106@RTC13106.1961740»
theorem version : site.anchor = { key := "CA:13106@RTC13106.1961740", digest := "cbf196b425f53cb4a56e0cc9047a6a62941739cab107af97b99dd40f65f1bba4" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.insurance, judgmentForPlaintiff := true, judgmentAgainstFTB := false, rtcCauseOfAction := 0, awardedCents := 10000, status := TaxLaw.CheckCalifornia.TaxpayerStatus.normal, balances := [{ account := TaxLaw.CheckCalifornia.Account.insurance, category := TaxLaw.CheckCalifornia.DebtKind.otherTax, dueCents := 2000, payable := true }, { account := TaxLaw.CheckCalifornia.Account.insurance, category := TaxLaw.CheckCalifornia.DebtKind.interest, dueCents := 200, payable := true }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { creditFirstCents := 2000, refundBalanceCents := 8000, refundTo := TaxLaw.CheckCalifornia.TaxRecipient.plaintiff, thisSectionRequiresTreasurerOnControllerWarrant := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:13106@RTC13106.1961740»
theorem «CA:13106@RTC13106.1961740» : Checked TaxLaw.StatutoryCases.«CA:13106@RTC13106.1961740» Registered.positions449 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:13106@RTC13106.1961740».rule.agrees⟩

namespace «CA:13108@RTC13108.201333130»
def site := TaxLaw.StatutoryCases.«CA:13108@RTC13108.201333130»
theorem version : site.anchor = { key := "CA:13108@RTC13108.201333130", digest := "54ea670d810fb448cc0f58893e210ceb61ba4203d40ff576eae6318a30cf7a3f" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.insurance, defendant := TaxLaw.CheckCalifornia.DefendantAuthority.taxAgency, recoveryOfPaidItem := some (TaxLaw.CheckCalifornia.PaidItem.tax), rtcCauseOfAction := 0, payerId := 1, broughtById := 2, inNameOfId := 2, assignments := [{ assigneeId := 2, acquiredUnderlyingBusiness := false, succeededToInterestByAcquisition := false }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { assigneeBar := true, separateOtherPayerBar := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:13108@RTC13108.201333130»
theorem «CA:13108@RTC13108.201333130» : Checked TaxLaw.StatutoryCases.«CA:13108@RTC13108.201333130» Registered.positions451 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:13108@RTC13108.201333130».rule.agrees⟩

namespace «CA:13201@RTC13201.199311423»
def site := TaxLaw.StatutoryCases.«CA:13201@RTC13201.199311423»
theorem version : site.anchor = { key := "CA:13201@RTC13201.199311423", digest := "888762e973b2cb436b5e84163939187575be587f5130b53b20957b2e591a3038" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 7.5", designation := "Nonadmitted Insurance Tax Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:13201@RTC13201.199311423»
theorem «CA:13201@RTC13201.199311423» : Checked TaxLaw.StatutoryCases.«CA:13201@RTC13201.199311423» Registered.positions456 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:13201@RTC13201.199311423».rule.agrees⟩

namespace «CA:13810.3@RTC13810.3.1982153515»
def site := TaxLaw.StatutoryCases.«CA:13810.3@RTC13810.3.1982153515»
theorem version : site.anchor = { key := "CA:13810.3@RTC13810.3.1982153515", digest := "e94a67e68044135b9d9132d632a19e689a385c11468e20373b1a994460610a95" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.permissionToCite
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 8, Chapter 7, Article 6", designation := "Uniform Act on Interstate Compromise of Death Taxes" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:13810.3@RTC13810.3.1982153515»
theorem «CA:13810.3@RTC13810.3.1982153515» : Checked TaxLaw.StatutoryCases.«CA:13810.3@RTC13810.3.1982153515» Registered.positions529 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:13810.3@RTC13810.3.1982153515».rule.agrees⟩

namespace «CA:13820.12@RTC13820.12.1982153515»
def site := TaxLaw.StatutoryCases.«CA:13820.12@RTC13820.12.1982153515»
theorem version : site.anchor = { key := "CA:13820.12@RTC13820.12.1982153515", digest := "9df4f2bf281fe43cb14812d3d184b09c151a60fc500281fe83b7399b3093e473" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.permissionToCite
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 8, Chapter 7, Article 7", designation := "Uniform Act on Interstate Arbitration of Death Taxes" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:13820.12@RTC13820.12.1982153515»
theorem «CA:13820.12@RTC13820.12.1982153515» : Checked TaxLaw.StatutoryCases.«CA:13820.12@RTC13820.12.1982153515» Registered.positions534 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:13820.12@RTC13820.12.1982153515».rule.agrees⟩

namespace «CA:16700@RTC16700.19771079»
def site := TaxLaw.StatutoryCases.«CA:16700@RTC16700.19771079»
theorem version : site.anchor = { key := "CA:16700@RTC16700.19771079", digest := "737a6be3131688d26453236b09ec3199712e880a6380204956d9e5741316a77c" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 9.5", designation := "Generation Skipping Transfer Tax Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:16700@RTC16700.19771079»
theorem «CA:16700@RTC16700.19771079» : Checked TaxLaw.StatutoryCases.«CA:16700@RTC16700.19771079» Registered.positions670 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:16700@RTC16700.19771079».rule.agrees⟩

namespace «CA:17001@RTC17001.1955939»
def site := TaxLaw.StatutoryCases.«CA:17001@RTC17001.1955939»
theorem version : site.anchor = { key := "CA:17001@RTC17001.1955939", digest := "cefee0a9962ad5acbc4476a78afafbcfa83e5829e7c4d116e15f75347e1eb8dd" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 10", designation := "Personal Income Tax Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17001@RTC17001.1955939»
theorem «CA:17001@RTC17001.1955939» : Checked TaxLaw.StatutoryCases.«CA:17001@RTC17001.1955939» Registered.positions721 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17001@RTC17001.1955939».rule.agrees⟩

namespace «CA:17016@RTC17016.1955939»
def site := TaxLaw.StatutoryCases.«CA:17016@RTC17016.1955939»
theorem version : site.anchor = { key := "CA:17016@RTC17016.1955939", digest := "a2316c48faf7e26a01f2ef6e4d0f9f3277f161afda43f5e42f1dc8051da40639" } := rfl
def input : site.rule.Facts := { wholeMonthsInState := 9, positiveRemainingFraction := true, adjudicatorAcceptedTemporaryOrTransitoryEvidence := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.Presumption.presumedResident)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17016@RTC17016.1955939»
theorem «CA:17016@RTC17016.1955939» : Checked TaxLaw.StatutoryCases.«CA:17016@RTC17016.1955939» Registered.positions737 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17016@RTC17016.1955939».rule.agrees⟩

namespace «CA:17024.5@RTC17024.5.20262361»
def site := TaxLaw.StatutoryCases.«CA:17024.5@RTC17024.5.20262361»
theorem version : site.anchor = { key := "CA:17024.5@RTC17024.5.20262361", digest := "972e2c8d5c00da78d99ee2f262702c86e3f4bf92cc769a62d3f45540bc65b7ab" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConformity.Query.amendment { enactment := { year := 2025, month := 7, day := 4 }, reference := TaxLaw.Conform.Reference.ordinary, kind := TaxLaw.Conform.Kind.codified, expressTreatment := TaxLaw.Conform.Treatment.ordinary, yearBegins := { year := 2025, month := 1, day := 1 }, event := { year := 2025, month := 9, day := 30 }, operativePeriod := { clock := TaxLaw.CheckEffective.Clock.taxableYearBeginning, first := { year := 2025, month := 1, day := 1 }, before := none } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.ConstructionLaw.Reply.enacted (TaxLaw.Conform.Result.tooRecent))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17024.5@RTC17024.5.20262361»
theorem «CA:17024.5@RTC17024.5.20262361» : Checked TaxLaw.StatutoryCases.«CA:17024.5@RTC17024.5.20262361» Registered.positions760 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17024.5@RTC17024.5.20262361».rule.agrees⟩

namespace «CA:17034@RTC17034.19938777.1»
def site := TaxLaw.StatutoryCases.«CA:17034@RTC17034.19938777.1»
theorem version : site.anchor = { key := "CA:17034@RTC17034.19938777.1", digest := "f91c2f6c6690c3e12afdda7e8816c32b04ed941b24366c9a0f819aff5553a05f" } := rfl
def input : site.rule.Facts := { partAffected := TaxLaw.CheckEffective.Part.personalIncome, change := TaxLaw.CheckEffective.Change.computation, provisionChanged := 17225, effective := { year := 2026, month := 9, day := 14 }, yearBegins := { year := 2025, month := 1, day := 1 }, event := { year := 2025, month := 10, day := 31 }, actProvides := TaxLaw.CheckEffective.Override.express { clock := TaxLaw.CheckEffective.Clock.taxableYearBeginning, first := { year := 2025, month := 1, day := 1 }, before := none } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special { period := { clock := TaxLaw.CheckEffective.Clock.taxableYearBeginning, first := { year := 2025, month := 1, day := 1 }, before := none }, reaches := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17034@RTC17034.19938777.1»
theorem «CA:17034@RTC17034.19938777.1» : Checked TaxLaw.StatutoryCases.«CA:17034@RTC17034.19938777.1» Registered.positions770 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17034@RTC17034.19938777.1».rule.agrees⟩

namespace «CA:17043@RTC17043.200412»
def site := TaxLaw.StatutoryCases.«CA:17043@RTC17043.200412»
theorem version : site.anchor = { key := "CA:17043@RTC17043.200412", digest := "809c5cdd22c29fa50a74cdedaec95f1ffafb8abd4ec5ce1c573f3dbe44c330ac" } := rfl
def input : site.rule.Facts := TaxLaw.CheckCalifornia.HealthBase.trustOrEstate541 800000 200050
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.HealthEffect.surcharge { addedCents := 50, wholeDollarsOnReturn := 1, sectionForPart10point2 := 17041, credits17039 := false, statusAndReindexing17041 := false, jointSplit17045 := false })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17043@RTC17043.200412»
theorem «CA:17043@RTC17043.200412» : Checked TaxLaw.StatutoryCases.«CA:17043@RTC17043.200412» Registered.positions785 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17043@RTC17043.200412».rule.agrees⟩

namespace «CA:17062.3@RTC17062.3.20252319»
def site := TaxLaw.StatutoryCases.«CA:17062.3@RTC17062.3.20252319»
theorem version : site.anchor = { key := "CA:17062.3@RTC17062.3.20252319", digest := "3754ac96c1183a0f5f4330b17a295500a2fa91a0069c5663b19627d560830e1b" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "56A", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "56A", labels := [] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17062.3@RTC17062.3.20252319»
theorem «CA:17062.3@RTC17062.3.20252319» : Checked TaxLaw.StatutoryCases.«CA:17062.3@RTC17062.3.20252319» Registered.positions833 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17062.3@RTC17062.3.20252319».rule.agrees⟩

namespace «CA:17062.5@RTC17062.5.199832215»
def site := TaxLaw.StatutoryCases.«CA:17062.5@RTC17062.5.199832215»
theorem version : site.anchor = { key := "CA:17062.5@RTC17062.5.199832215", digest := "bcb47442c845143912a32ae66cbf769b1ce58fbd5622f0a61b610487a49fdd10" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "55", labels := ["b", "3"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "55", labels := ["b", "3"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17062.5@RTC17062.5.199832215»
theorem «CA:17062.5@RTC17062.5.199832215» : Checked TaxLaw.StatutoryCases.«CA:17062.5@RTC17062.5.199832215» Registered.positions834 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17062.5@RTC17062.5.199832215».rule.agrees⟩

namespace «CA:17083@RTC17083.199998714»
def site := TaxLaw.StatutoryCases.«CA:17083@RTC17083.199998714»
theorem version : site.anchor = { key := "CA:17083@RTC17083.199998714", digest := "39d27bc9d4b215ef911511afab5fc81bbf2e2e75373737ebfefbb662b872c502" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "85", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "85", labels := [] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17083@RTC17083.199998714»
theorem «CA:17083@RTC17083.199998714» : Checked TaxLaw.StatutoryCases.«CA:17083@RTC17083.199998714» Registered.positions848 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17083@RTC17083.199998714».rule.agrees⟩

namespace «CA:17131.5@RTC17131.5.20056917.6»
def site := TaxLaw.StatutoryCases.«CA:17131.5@RTC17131.5.20056917.6»
theorem version : site.anchor = { key := "CA:17131.5@RTC17131.5.20056917.6", digest := "99723d8a49199ed7041e72b3ebe363f25ba59a984bd92068c501df80cb481373" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "125", labels := ["d", "2", "D"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "125", labels := ["d", "2", "D"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17131.5@RTC17131.5.20056917.6»
theorem «CA:17131.5@RTC17131.5.20056917.6» : Checked TaxLaw.StatutoryCases.«CA:17131.5@RTC17131.5.20056917.6» Registered.positions878 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17131.5@RTC17131.5.20056917.6».rule.agrees⟩

namespace «CA:17138.5@RTC17138.5.20227492»
def site := TaxLaw.StatutoryCases.«CA:17138.5@RTC17138.5.20227492»
theorem version : site.anchor = { key := "CA:17138.5@RTC17138.5.20227492", digest := "208ed7de80157e0837444001c9fa52df90d71b207507e4e58594428a7b9ded3b" } := rfl
def input : site.rule.Facts := TaxLaw.CheckWildfire.Question.payment { taxYear := 2025, incident := TaxLaw.Disaster.Incident.camp2018, applicableCounty := "Butte", relatesToCAFire := true, governorEmergencyOrStaffordEmergencyOrMajor := true, inDamagedArea := true, ownershipOfRealProperty := true, residence := false, placeOfBusiness := false, expensesIncurred := true, expensesPaid := true, source := TaxLaw.Disaster.Origin.fireVictimsTrust8053, amount := 30000 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckWildfire.Answer.eligibility { excluded := 30000, requiredInformation := TaxLaw.Disaster.Documentation.annualListToFTBOnRequest, specialOneYearWindowForPreenactmentBarredRefunds := true, repealStamp := 20280101 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17138.5@RTC17138.5.20227492»
theorem «CA:17138.5@RTC17138.5.20227492» : Checked TaxLaw.StatutoryCases.«CA:17138.5@RTC17138.5.20227492» Registered.positions903 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17138.5@RTC17138.5.20227492».rule.agrees⟩

namespace «CA:17138.6@RTC17138.6.20228412»
def site := TaxLaw.StatutoryCases.«CA:17138.6@RTC17138.6.20228412»
theorem version : site.anchor = { key := "CA:17138.6@RTC17138.6.20228412", digest := "ab6d57491c64af5b6775a2138a002c5626c68f9ad97ff7d8ad3fe83f2a2cb99b" } := rfl
def input : site.rule.Facts := TaxLaw.CheckWildfire.Question.payment { taxYear := 2025, incident := TaxLaw.Disaster.Incident.woolsey2018, applicableCounty := "Ventura", relatesToCAFire := true, governorEmergencyOrStaffordEmergencyOrMajor := true, inDamagedArea := true, ownershipOfRealProperty := true, residence := false, placeOfBusiness := false, expensesIncurred := true, expensesPaid := true, source := TaxLaw.Disaster.Origin.southernCaliforniaEdison, amount := 30000 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckWildfire.Answer.eligibility { excluded := 30000, requiredInformation := TaxLaw.Disaster.Documentation.prescribedSettlementProofToFTBOnRequest, specialOneYearWindowForPreenactmentBarredRefunds := true, repealStamp := 20271201 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17138.6@RTC17138.6.20228412»
theorem «CA:17138.6@RTC17138.6.20228412» : Checked TaxLaw.StatutoryCases.«CA:17138.6@RTC17138.6.20228412» Registered.positions904 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17138.6@RTC17138.6.20228412».rule.agrees⟩

namespace «CA:17138.7@RTC17138.7.20251121»
def site := TaxLaw.StatutoryCases.«CA:17138.7@RTC17138.7.20251121»
theorem version : site.anchor = { key := "CA:17138.7@RTC17138.7.20251121", digest := "2599618d1acc1345eda6566796185bcff280bc45d6739bbc0f66eea7b8089832" } := rfl
def input : site.rule.Facts := TaxLaw.CheckWildfire.Question.payment { taxYear := 2025, incident := TaxLaw.Disaster.Incident.other, applicableCounty := "Los Angeles", relatesToCAFire := true, governorEmergencyOrStaffordEmergencyOrMajor := true, inDamagedArea := true, ownershipOfRealProperty := true, residence := false, placeOfBusiness := false, expensesIncurred := true, expensesPaid := true, source := TaxLaw.Disaster.Origin.otherSettlement, amount := 30000 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckWildfire.Answer.eligibility { excluded := 30000, requiredInformation := TaxLaw.Disaster.Documentation.prescribedSettlementProofToFTBOrClaimantAndTaxpayerMustProvideInformationOnRequest, specialOneYearWindowForPreenactmentBarredRefunds := false, repealStamp := 20301201 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17138.7@RTC17138.7.20251121»
theorem «CA:17138.7@RTC17138.7.20251121» : Checked TaxLaw.StatutoryCases.«CA:17138.7@RTC17138.7.20251121» Registered.positions905 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17138.7@RTC17138.7.20251121».rule.agrees⟩

namespace «CA:17138.8@RTC17138.8.20262611»
def site := TaxLaw.StatutoryCases.«CA:17138.8@RTC17138.8.20262611»
theorem version : site.anchor = { key := "CA:17138.8@RTC17138.8.20262611", digest := "aa8ac45744890dc18bf29397ce414d34eeeb4e35aa7d863aeae95b8f86a278d9" } := rfl
def input : site.rule.Facts := TaxLaw.CheckWildfire.Question.hardening { activity := TaxLaw.ExclusionLaw.HardeningWork.fuelModification, taxYear := 2025, authority := TaxLaw.ExclusionLaw.FireProgram.publicResources91510, ownsTarget := true, reducesRiskToResidentialStructureOrContents := false, eligibleActivityFinancialAssistanceReceived := 2500 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckWildfire.Answer.excluded 2500)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17138.8@RTC17138.8.20262611»
theorem «CA:17138.8@RTC17138.8.20262611» : Checked TaxLaw.StatutoryCases.«CA:17138.8@RTC17138.8.20262611» Registered.positions906 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17138.8@RTC17138.8.20262611».rule.agrees⟩

namespace «CA:17139.2@RTC17139.2.2023555»
def site := TaxLaw.StatutoryCases.«CA:17139.2@RTC17139.2.2023555»
theorem version : site.anchor = { key := "CA:17139.2@RTC17139.2.2023555", digest := "c85b9c11dc9c65925d7da9018c7c271012e86613627638fa66102548fbc8727c" } := rfl
def input : site.rule.Facts := TaxLaw.CheckWildfire.Question.payment { taxYear := 2025, incident := TaxLaw.Disaster.Incident.kincade2019, applicableCounty := "Sonoma", relatesToCAFire := true, governorEmergencyOrStaffordEmergencyOrMajor := true, inDamagedArea := true, ownershipOfRealProperty := true, residence := false, placeOfBusiness := false, expensesIncurred := true, expensesPaid := true, source := TaxLaw.Disaster.Origin.pgeOrSubsidiary, amount := 30000 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckWildfire.Answer.eligibility { excluded := 30000, requiredInformation := TaxLaw.Disaster.Documentation.prescribedSettlementProofToFTBOnRequest, specialOneYearWindowForPreenactmentBarredRefunds := false, repealStamp := 20281201 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17139.2@RTC17139.2.2023555»
theorem «CA:17139.2@RTC17139.2.2023555» : Checked TaxLaw.StatutoryCases.«CA:17139.2@RTC17139.2.2023555» Registered.positions908 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17139.2@RTC17139.2.2023555».rule.agrees⟩

namespace «CA:17139.3@RTC17139.3.2023556»
def site := TaxLaw.StatutoryCases.«CA:17139.3@RTC17139.3.2023556»
theorem version : site.anchor = { key := "CA:17139.3@RTC17139.3.2023556", digest := "3b5025af504ed3bc0a9a902811e49d76b5e781abf181dd7fcecc05f99588e132" } := rfl
def input : site.rule.Facts := TaxLaw.CheckWildfire.Question.payment { taxYear := 2025, incident := TaxLaw.Disaster.Incident.zogg2020, applicableCounty := "Tehama", relatesToCAFire := true, governorEmergencyOrStaffordEmergencyOrMajor := true, inDamagedArea := true, ownershipOfRealProperty := true, residence := false, placeOfBusiness := false, expensesIncurred := true, expensesPaid := true, source := TaxLaw.Disaster.Origin.pgeOrSubsidiary, amount := 30000 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckWildfire.Answer.eligibility { excluded := 30000, requiredInformation := TaxLaw.Disaster.Documentation.prescribedSettlementProofToFTBOnRequest, specialOneYearWindowForPreenactmentBarredRefunds := false, repealStamp := 20281201 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17139.3@RTC17139.3.2023556»
theorem «CA:17139.3@RTC17139.3.2023556» : Checked TaxLaw.StatutoryCases.«CA:17139.3@RTC17139.3.2023556» Registered.positions909 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17139.3@RTC17139.3.2023556».rule.agrees⟩

namespace «CA:17139.6@RTC17139.6.200569112»
def site := TaxLaw.StatutoryCases.«CA:17139.6@RTC17139.6.200569112»
theorem version : site.anchor = { key := "CA:17139.6@RTC17139.6.200569112", digest := "bf9705f8c8991bd3ea56ba8fdc8beafb7a11e0526cb8a991032a9aa3f4f69f3b" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "139A", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "139A", labels := [] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17139.6@RTC17139.6.200569112»
theorem «CA:17139.6@RTC17139.6.200569112» : Checked TaxLaw.StatutoryCases.«CA:17139.6@RTC17139.6.200569112» Registered.positions911 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17139.6@RTC17139.6.200569112».rule.agrees⟩

namespace «CA:17149.1@RTC17149.1.202523122»
def site := TaxLaw.StatutoryCases.«CA:17149.1@RTC17149.1.202523122»
theorem version : site.anchor = { key := "CA:17149.1@RTC17149.1.202523122", digest := "1cd3653e61b4ca4513b228f77f8a798f19696a8e79a5f70dbc4adae828df1be8" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "132", labels := ["f", "8"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "132", labels := ["f", "8"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17149.1@RTC17149.1.202523122»
theorem «CA:17149.1@RTC17149.1.202523122» : Checked TaxLaw.StatutoryCases.«CA:17149.1@RTC17149.1.202523122» Registered.positions928 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17149.1@RTC17149.1.202523122».rule.agrees⟩

namespace «CA:17149.2@RTC17149.2.202523123»
def site := TaxLaw.StatutoryCases.«CA:17149.2@RTC17149.2.202523123»
theorem version : site.anchor = { key := "CA:17149.2@RTC17149.2.202523123", digest := "1f4c6e46d402b22ccbb055dd59b5ed598e79c281b169ad319e72cfdd9acb08f6" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "132", labels := ["g", "2"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "132", labels := ["g", "2"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17149.2@RTC17149.2.202523123»
theorem «CA:17149.2@RTC17149.2.202523123» : Checked TaxLaw.StatutoryCases.«CA:17149.2@RTC17149.2.202523123» Registered.positions929 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17149.2@RTC17149.2.202523123».rule.agrees⟩

namespace «CA:17156.1@RTC17156.1.20262368»
def site := TaxLaw.StatutoryCases.«CA:17156.1@RTC17156.1.20262368»
theorem version : site.anchor = { key := "CA:17156.1@RTC17156.1.20262368", digest := "187a8cee5d4eb3cab3e6a64b69710b2de1e2d98bc86bbf30921ef480667f5489" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "139F", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.incorporatedWithStateModifications { number := "139F", labels := [] } { year := 2025, month := 1, day := 1 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17156.1@RTC17156.1.20262368»
theorem «CA:17156.1@RTC17156.1.20262368» : Checked TaxLaw.StatutoryCases.«CA:17156.1@RTC17156.1.20262368» Registered.positions939 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17156.1@RTC17156.1.20262368».rule.agrees⟩

namespace «CA:17158.5@RTC17158.5.202523126»
def site := TaxLaw.StatutoryCases.«CA:17158.5@RTC17158.5.202523126»
theorem version : site.anchor = { key := "CA:17158.5@RTC17158.5.202523126", digest := "bb5cac6da17cccd2a33f4179f7d579e3a03f490f33a9de80890f1a1665332b47" } := rfl
def input : site.rule.Facts := { federal := { taxYear := 2025, paidToOrForIndividual := true, declaration165iForestOrRangeFire := some { year := 2018, month := 11, day := 12 }, compensatesResultingHarm := true, gross := 30000, otherwiseCompensatedPortion := 2000, lostWagesPaidByEmployerPortion := 0 }, california := { taxYear := 2025, incident := TaxLaw.Disaster.Incident.camp2018, applicableCounty := "Butte", relatesToCAFire := true, governorEmergencyOrStaffordEmergencyOrMajor := true, inDamagedArea := true, ownershipOfRealProperty := true, residence := false, placeOfBusiness := false, expensesIncurred := true, expensesPaid := true, source := TaxLaw.Disaster.Origin.fireVictimsTrust8053, amount := 30000 } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { federalAuthority := TaxLaw.Disaster.Authority.publicLaw118_148, federalExclusionAndDoubleBenefitCap := 28000, californiaRoutes := [TaxLaw.Disaster.Route.trust, TaxLaw.Disaster.Route.general], californiaExclusion := 30000, adjustmentFromFederal := -2000 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17158.5@RTC17158.5.202523126»
theorem «CA:17158.5@RTC17158.5.202523126» : Checked TaxLaw.StatutoryCases.«CA:17158.5@RTC17158.5.202523126» Registered.positions949 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17158.5@RTC17158.5.202523126».rule.agrees⟩

namespace «CA:17201.4@RTC17201.4.200569119»
def site := TaxLaw.StatutoryCases.«CA:17201.4@RTC17201.4.200569119»
theorem version : site.anchor = { key := "CA:17201.4@RTC17201.4.200569119", digest := "addf21fca7965cc9832c75f05e44fda6e4b932640603ee07fdbe54d604c34e5f" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "179B", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "179B", labels := [] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17201.4@RTC17201.4.200569119»
theorem «CA:17201.4@RTC17201.4.200569119» : Checked TaxLaw.StatutoryCases.«CA:17201.4@RTC17201.4.200569119» Registered.positions961 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17201.4@RTC17201.4.200569119».rule.agrees⟩

namespace «CA:17201.5@RTC17201.5.200569120»
def site := TaxLaw.StatutoryCases.«CA:17201.5@RTC17201.5.200569120»
theorem version : site.anchor = { key := "CA:17201.5@RTC17201.5.200569120", digest := "5d4cdfeceba7303319f6c1f65b0accd7acb3726c51192223d840655a2296595d" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "181", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "181", labels := [] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17201.5@RTC17201.5.200569120»
theorem «CA:17201.5@RTC17201.5.200569120» : Checked TaxLaw.StatutoryCases.«CA:17201.5@RTC17201.5.200569120» Registered.positions962 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17201.5@RTC17201.5.200569120».rule.agrees⟩

namespace «CA:17201.6@RTC17201.6.202523129»
def site := TaxLaw.StatutoryCases.«CA:17201.6@RTC17201.6.202523129»
theorem version : site.anchor = { key := "CA:17201.6@RTC17201.6.202523129", digest := "68ddb270dedcb4499c1186763194f035d8394b455fe3c3724e58f11505c9d3eb" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "199A", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "199A", labels := [] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17201.6@RTC17201.6.202523129»
theorem «CA:17201.6@RTC17201.6.202523129» : Checked TaxLaw.StatutoryCases.«CA:17201.6@RTC17201.6.202523129» Registered.positions963 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17201.6@RTC17201.6.202523129».rule.agrees⟩

namespace «CA:17204.2@RTC17204.2.202523131»
def site := TaxLaw.StatutoryCases.«CA:17204.2@RTC17204.2.202523131»
theorem version : site.anchor = { key := "CA:17204.2@RTC17204.2.202523131", digest := "50421987a7b76265e68f02c63c96dde9ec76d72cefcc85759962c50e28370842" } := rfl
def input : site.rule.Facts := TaxLaw.DamageLaw.Question.gaming { loss := 9700, otherwiseAllowedRelatedExpense := 480, winnings := 10000 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.DamageLaw.Reply.gaming (97000, 480))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17204.2@RTC17204.2.202523131»
theorem «CA:17204.2@RTC17204.2.202523131» : Checked TaxLaw.StatutoryCases.«CA:17204.2@RTC17204.2.202523131» Registered.positions968 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17204.2@RTC17204.2.202523131».rule.agrees⟩

namespace «CA:17204@RTC17204.202523130»
def site := TaxLaw.StatutoryCases.«CA:17204@RTC17204.202523130»
theorem version : site.anchor = { key := "CA:17204@RTC17204.202523130", digest := "32c633f93b1ef6da829f2260fd258b88fd5111e499a05e173451a06a7993898d" } := rfl
def input : site.rule.Facts := TaxLaw.DamageLaw.Question.personal { groupedEvents := [{ identifier := 101, day := { year := 2025, month := 1, day := 8 }, federalAttribution := TaxLaw.Casualty.FederalFinding.stafford401MajorInArea { year := 2025, month := 1, day := 7 }, inPresidentDesignatedArea := true, governorEmergencyInCA := true, electPriorFederal := false, electPriorCA := false, assets := [{ adjustedFedBasis := 90000, adjustedCABasis := 78000, declineInFairMarketValue := 100000, paidOrExpectedCompensation := 20000, coveredPortionLostThroughUntimelyClaim := 0, estateTaxLossClaimed := false }, { adjustedFedBasis := 4000, adjustedCABasis := 4000, declineInFairMarketValue := 3000, paidOrExpectedCompensation := 0, coveredPortionLostThroughUntimelyClaim := 0, estateTaxLossClaimed := false }] }, { identifier := 102, day := { year := 2025, month := 1, day := 8 }, federalAttribution := TaxLaw.Casualty.FederalFinding.notFederal, inPresidentDesignatedArea := false, governorEmergencyInCA := true, electPriorFederal := false, electPriorCA := false, assets := [{ adjustedFedBasis := 58000, adjustedCABasis := 58000, declineInFairMarketValue := 50100, paidOrExpectedCompensation := 30000, coveredPortionLostThroughUntimelyClaim := 0, estateTaxLossClaimed := false }] }], recognizedPersonalInvoluntaryGainsBothIfJoint := 27000, adjustedIncomeBothIfJoint := 100000 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.DamageLaw.Reply.personal { totals := { precedingRawLoss := 0, offsetsOnly := 0, ordinaryLoss := 80900, specialLoss := 0 }, taxableAsCapital := false, excessGain := 0, lossesAgainstGains := 27000, usableEitherElection := 0, additionalIfItemizing := 43900 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17204@RTC17204.202523130»
theorem «CA:17204@RTC17204.202523130» : Checked TaxLaw.StatutoryCases.«CA:17204@RTC17204.202523130» Registered.positions969 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17204@RTC17204.202523130».rule.agrees⟩

namespace «CA:17215.1@RTC17215.1.200569126.5»
def site := TaxLaw.StatutoryCases.«CA:17215.1@RTC17215.1.200569126.5»
theorem version : site.anchor = { key := "CA:17215.1@RTC17215.1.200569126.5", digest := "cc56fabf4ac29317dbd887c8321fb630bf4865a3a7d1a74777e9b6c081bf139d" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "220", labels := ["f", "5"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "220", labels := ["f", "5"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17215.1@RTC17215.1.200569126.5»
theorem «CA:17215.1@RTC17215.1.200569126.5» : Checked TaxLaw.StatutoryCases.«CA:17215.1@RTC17215.1.200569126.5» Registered.positions985 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17215.1@RTC17215.1.200569126.5».rule.agrees⟩

namespace «CA:17215.4@RTC17215.4.200569126.6»
def site := TaxLaw.StatutoryCases.«CA:17215.4@RTC17215.4.200569126.6»
theorem version : site.anchor = { key := "CA:17215.4@RTC17215.4.200569126.6", digest := "10194f33e7d8f9f4374e59fa7678a306f0822ad4d7dcbce044f7b312ff52938e" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "223", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "223", labels := [] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17215.4@RTC17215.4.200569126.6»
theorem «CA:17215.4@RTC17215.4.200569126.6» : Checked TaxLaw.StatutoryCases.«CA:17215.4@RTC17215.4.200569126.6» Registered.positions986 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17215.4@RTC17215.4.200569126.6».rule.agrees⟩

namespace «CA:17250.2@RTC17250.2.202523138»
def site := TaxLaw.StatutoryCases.«CA:17250.2@RTC17250.2.202523138»
theorem version : site.anchor = { key := "CA:17250.2@RTC17250.2.202523138", digest := "5046cb2153de498df571cc1a2eef09b02bcb5c490c0ca1f5d8f4e067d829a961" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "170", labels := ["p"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "170", labels := ["p"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17250.2@RTC17250.2.202523138»
theorem «CA:17250.2@RTC17250.2.202523138» : Checked TaxLaw.StatutoryCases.«CA:17250.2@RTC17250.2.202523138» Registered.positions998 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17250.2@RTC17250.2.202523138».rule.agrees⟩

namespace «CA:17256@RTC17256.200569132»
def site := TaxLaw.StatutoryCases.«CA:17256@RTC17256.200569132»
theorem version : site.anchor = { key := "CA:17256@RTC17256.200569132", digest := "d5a245562f23c2f40c0a1728e1d94e402ca665cf0d62062bb670fcbacf5af929" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "179A", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "179A", labels := [] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17256@RTC17256.200569132»
theorem «CA:17256@RTC17256.200569132» : Checked TaxLaw.StatutoryCases.«CA:17256@RTC17256.200569132» Registered.positions1002 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17256@RTC17256.200569132».rule.agrees⟩

namespace «CA:17257.2@RTC17257.2.20101423»
def site := TaxLaw.StatutoryCases.«CA:17257.2@RTC17257.2.20101423»
theorem version : site.anchor = { key := "CA:17257.2@RTC17257.2.20101423", digest := "5647cf580e6b36c808dddc02e6b7e4824fa225b595b61c8d3d951fc3b29b0925" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "179D", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "179D", labels := [] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17257.2@RTC17257.2.20101423»
theorem «CA:17257.2@RTC17257.2.20101423» : Checked TaxLaw.StatutoryCases.«CA:17257.2@RTC17257.2.20101423» Registered.positions1003 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17257.2@RTC17257.2.20101423».rule.agrees⟩

namespace «CA:17257.4@RTC17257.4.20101424»
def site := TaxLaw.StatutoryCases.«CA:17257.4@RTC17257.4.20101424»
theorem version : site.anchor = { key := "CA:17257.4@RTC17257.4.20101424", digest := "462ff62372c61a486b65c44628a312a2bd274f1e01ffe6515b1576d1a43f28c0" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "179E", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "179E", labels := [] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17257.4@RTC17257.4.20101424»
theorem «CA:17257.4@RTC17257.4.20101424» : Checked TaxLaw.StatutoryCases.«CA:17257.4@RTC17257.4.20101424» Registered.positions1004 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17257.4@RTC17257.4.20101424».rule.agrees⟩

namespace «CA:17257@RTC17257.20101422»
def site := TaxLaw.StatutoryCases.«CA:17257@RTC17257.20101422»
theorem version : site.anchor = { key := "CA:17257@RTC17257.20101422", digest := "ef520c52e041a6a95e753ba1447fa18869e126952da4e5701f4d823a74e38f9a" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "179C", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "179C", labels := [] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17257@RTC17257.20101422»
theorem «CA:17257@RTC17257.20101422» : Checked TaxLaw.StatutoryCases.«CA:17257@RTC17257.20101422» Registered.positions1005 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17257@RTC17257.20101422».rule.agrees⟩

namespace «CA:17275.2@RTC17275.2.20101425»
def site := TaxLaw.StatutoryCases.«CA:17275.2@RTC17275.2.20101425»
theorem version : site.anchor = { key := "CA:17275.2@RTC17275.2.20101425", digest := "601452079f2710dd7f3446ed0d79ea2f2d50ddbd45679c55fd74d38ef62b3051" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "170", labels := ["e", "3", "C"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "170", labels := ["e", "3", "C"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17275.2@RTC17275.2.20101425»
theorem «CA:17275.2@RTC17275.2.20101425» : Checked TaxLaw.StatutoryCases.«CA:17275.2@RTC17275.2.20101425» Registered.positions1012 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17275.2@RTC17275.2.20101425».rule.agrees⟩

namespace «CA:17279.6@RTC17279.6.20101429»
def site := TaxLaw.StatutoryCases.«CA:17279.6@RTC17279.6.20101429»
theorem version : site.anchor = { key := "CA:17279.6@RTC17279.6.20101429", digest := "c02c1cd3df233d6507170d3ec6ea8c84a2ba2f7827141a4798a1579cd0c9d359" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "198A", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "198A", labels := [] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17279.6@RTC17279.6.20101429»
theorem «CA:17279.6@RTC17279.6.20101429» : Checked TaxLaw.StatutoryCases.«CA:17279.6@RTC17279.6.20101429» Registered.positions1029 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17279.6@RTC17279.6.20101429».rule.agrees⟩

namespace «CA:17322.5@RTC17322.5.202523147»
def site := TaxLaw.StatutoryCases.«CA:17322.5@RTC17322.5.202523147»
theorem version : site.anchor = { key := "CA:17322.5@RTC17322.5.202523147", digest := "3038b12cddebde33082c71534938d27162d45d09de3ad1f2a02a56c7cd8c11a1" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "381", labels := ["c", "20"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "381", labels := ["c", "20"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17322.5@RTC17322.5.202523147»
theorem «CA:17322.5@RTC17322.5.202523147» : Checked TaxLaw.StatutoryCases.«CA:17322.5@RTC17322.5.202523147» Registered.positions1047 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17322.5@RTC17322.5.202523147».rule.agrees⟩

namespace «CA:17324@RTC17324.202523149»
def site := TaxLaw.StatutoryCases.«CA:17324@RTC17324.202523149»
theorem version : site.anchor = { key := "CA:17324@RTC17324.202523149", digest := "0fa68135eb05ee7b8186bb839a3130d2a9440f100572e7f3b169b4cb34dbe16c" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "312", labels := ["k", "3", "B", "ii"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "312", labels := ["k", "3", "B", "ii"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17324@RTC17324.202523149»
theorem «CA:17324@RTC17324.202523149» : Checked TaxLaw.StatutoryCases.«CA:17324@RTC17324.202523149» Registered.positions1050 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17324@RTC17324.202523149».rule.agrees⟩

namespace «CA:17553@RTC17553.199998740»
def site := TaxLaw.StatutoryCases.«CA:17553@RTC17553.199998740»
theorem version : site.anchor = { key := "CA:17553@RTC17553.199998740", digest := "f39cb4a67b14910ac6e467365e4d6b6a46bacf21ef12701b6bcc7ac6d590d149" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "454", labels := ["c"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "454", labels := ["c"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17553@RTC17553.199998740»
theorem «CA:17553@RTC17553.199998740» : Checked TaxLaw.StatutoryCases.«CA:17553@RTC17553.199998740» Registered.positions1081 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17553@RTC17553.199998740».rule.agrees⟩

namespace «CA:17732@RTC17732.199998746»
def site := TaxLaw.StatutoryCases.«CA:17732@RTC17732.199998746»
theorem version : site.anchor = { key := "CA:17732@RTC17732.199998746", digest := "eea2e1ad18796eb285714fee198718a5e39cdb0aa864e58821223f11765fe5c1" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "642", labels := ["b"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "642", labels := ["b"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17732@RTC17732.199998746»
theorem «CA:17732@RTC17732.199998746» : Checked TaxLaw.StatutoryCases.«CA:17732@RTC17732.199998746» Registered.positions1112 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17732@RTC17732.199998746».rule.agrees⟩

namespace «CA:17734.6@RTC17734.6.200569137.6»
def site := TaxLaw.StatutoryCases.«CA:17734.6@RTC17734.6.200569137.6»
theorem version : site.anchor = { key := "CA:17734.6@RTC17734.6.200569137.6", digest := "8d606dd619a2aab0a82d52b3a9a7c28b10d4c14d322dff8d8c745aa735a27ee9" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "646", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "646", labels := [] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17734.6@RTC17734.6.200569137.6»
theorem «CA:17734.6@RTC17734.6.200569137.6» : Checked TaxLaw.StatutoryCases.«CA:17734.6@RTC17734.6.200569137.6» Registered.positions1114 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17734.6@RTC17734.6.200569137.6».rule.agrees⟩

namespace «CA:17760@RTC17760.200569138»
def site := TaxLaw.StatutoryCases.«CA:17760@RTC17760.200569138»
theorem version : site.anchor = { key := "CA:17760@RTC17760.200569138", digest := "3235859281ee6814a61b67ee4abc3ca376e45add72d17c60026cb4623c876325" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "684", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "684", labels := [] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17760@RTC17760.200569138»
theorem «CA:17760@RTC17760.200569138» : Checked TaxLaw.StatutoryCases.«CA:17760@RTC17760.200569138» Registered.positions1127 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17760@RTC17760.200569138».rule.agrees⟩

namespace «CA:17856@RTC17856.200318514»
def site := TaxLaw.StatutoryCases.«CA:17856@RTC17856.200318514»
theorem version : site.anchor = { key := "CA:17856@RTC17856.200318514", digest := "e23cc44a65fc191925f2826e554374a5f2911e78643c7360c279336261a12909" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "751", labels := ["d", "3"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "751", labels := ["d", "3"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17856@RTC17856.200318514»
theorem «CA:17856@RTC17856.200318514» : Checked TaxLaw.StatutoryCases.«CA:17856@RTC17856.200318514» Registered.positions1135 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17856@RTC17856.200318514».rule.agrees⟩

namespace «CA:17857@RTC17857.199998750»
def site := TaxLaw.StatutoryCases.«CA:17857@RTC17857.199998750»
theorem version : site.anchor = { key := "CA:17857@RTC17857.199998750", digest := "054a17cd741f3656dcbc7e36b38776514edd67f8bde4adadeeb4305037013809" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "751", labels := ["e"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "751", labels := ["e"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:17857@RTC17857.199998750»
theorem «CA:17857@RTC17857.199998750» : Checked TaxLaw.StatutoryCases.«CA:17857@RTC17857.199998750» Registered.positions1136 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:17857@RTC17857.199998750».rule.agrees⟩

namespace «CA:18038.4@RTC18038.4.199832240»
def site := TaxLaw.StatutoryCases.«CA:18038.4@RTC18038.4.199832240»
theorem version : site.anchor = { key := "CA:18038.4@RTC18038.4.199832240", digest := "cdda78d168e9796ce6bbfe57c02358c3cbb10532e6be62a0ba7b331d3fac68fe" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "1045", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "1045", labels := [] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:18038.4@RTC18038.4.199832240»
theorem «CA:18038.4@RTC18038.4.199832240» : Checked TaxLaw.StatutoryCases.«CA:18038.4@RTC18038.4.199832240» Registered.positions1175 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:18038.4@RTC18038.4.199832240».rule.agrees⟩

namespace «CA:18038@RTC18038.200318520»
def site := TaxLaw.StatutoryCases.«CA:18038@RTC18038.200318520»
theorem version : site.anchor = { key := "CA:18038@RTC18038.200318520", digest := "89e3ac52c047ce5da030b173be06f2029ab55d1c82b473849f05e47113ca8702" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "1040", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "1040", labels := [] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:18038@RTC18038.200318520»
theorem «CA:18038@RTC18038.200318520» : Checked TaxLaw.StatutoryCases.«CA:18038@RTC18038.200318520» Registered.positions1176 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:18038@RTC18038.200318520».rule.agrees⟩

namespace «CA:18045@RTC18045.202523161»
def site := TaxLaw.StatutoryCases.«CA:18045@RTC18045.202523161»
theorem version : site.anchor = { key := "CA:18045@RTC18045.202523161", digest := "414af68df9ec7b86a2a573baac00a9941e6a81194ea9438f610a7955141bc7ea" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "1061", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "1061", labels := [] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:18045@RTC18045.202523161»
theorem «CA:18045@RTC18045.202523161» : Checked TaxLaw.StatutoryCases.«CA:18045@RTC18045.202523161» Registered.positions1180 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:18045@RTC18045.202523161».rule.agrees⟩

namespace «CA:18152@RTC18152.201892197»
def site := TaxLaw.StatutoryCases.«CA:18152@RTC18152.201892197»
theorem version : site.anchor = { key := "CA:18152@RTC18152.201892197", digest := "e4824a147e51fe376742efd42e1b1cfd2c01eae7fb8983d5397968cf0354f10d" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.personalIncome, reference := { number := "1202", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "1202", labels := [] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:18152@RTC18152.201892197»
theorem «CA:18152@RTC18152.201892197» : Checked TaxLaw.StatutoryCases.«CA:18152@RTC18152.201892197» Registered.positions1184 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:18152@RTC18152.201892197».rule.agrees⟩

namespace «CA:18415@RTC18415.20008624»
def site := TaxLaw.StatutoryCases.«CA:18415@RTC18415.20008624»
theorem version : site.anchor = { key := "CA:18415@RTC18415.20008624", digest := "273629152641fa9b70ea9435a9422bf2b8c24e8b16b086efbc7ebff123703aac" } := rfl
def input : site.rule.Facts := { partAffected := TaxLaw.CheckEffective.Part.procedure, change := TaxLaw.CheckEffective.Change.computation, provisionChanged := 19136, effective := { year := 2026, month := 9, day := 14 }, yearBegins := { year := 2025, month := 1, day := 1 }, event := { year := 2025, month := 10, day := 31 }, actProvides := TaxLaw.CheckEffective.Override.absent }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { period := { clock := TaxLaw.CheckEffective.Clock.taxableYearBeginning, first := { year := 2027, month := 1, day := 1 }, before := none }, reaches := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:18415@RTC18415.20008624»
theorem «CA:18415@RTC18415.20008624» : Checked TaxLaw.StatutoryCases.«CA:18415@RTC18415.20008624» Registered.positions1218 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:18415@RTC18415.20008624».rule.agrees⟩

namespace «CA:19034@RTC19034.199993110»
def site := TaxLaw.StatutoryCases.«CA:19034@RTC19034.199993110»
theorem version : site.anchor = { key := "CA:19034@RTC19034.199993110", digest := "f1fa369c0c50aca867e857511aa68973005d6aa19735eeede229425ed74a11cd" } := rfl
def input : site.rule.Facts := { notice := TaxLaw.CheckCalifornia.Letter.ftbProposedDeficiency, givesReasons := true, givesComputation := true, givesLastProtestDayDeterminedByFTB := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special { supplyReasons := false, supplyComputation := false, supplyProtestDeadline19041 := true, omittedDateAloneInvalidates := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:19034@RTC19034.199993110»
theorem «CA:19034@RTC19034.199993110» : Checked TaxLaw.StatutoryCases.«CA:19034@RTC19034.199993110» Registered.positions1414 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:19034@RTC19034.199993110».rule.agrees⟩

namespace «CA:19035@RTC19035.201650108»
def site := TaxLaw.StatutoryCases.«CA:19035@RTC19035.201650108»
theorem version : site.anchor = { key := "CA:19035@RTC19035.201650108", digest := "c299ac39b499f02a492dfc62dc87448644a928979968d416f3b1d614e03acc72" } := rfl
def input : site.rule.Facts := { notice := TaxLaw.CheckCalifornia.Letter.ftbProposedDeficiency, filed := TaxLaw.CheckCalifornia.FilingUnit.registeredPartnersJoint, firstInformedFTBSeparateResidences := false, secondInformedFTBSeparateResidences := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.JointMail.mustMailDuplicateOriginalsToEachInstead)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:19035@RTC19035.201650108»
theorem «CA:19035@RTC19035.201650108» : Checked TaxLaw.StatutoryCases.«CA:19035@RTC19035.201650108» Registered.positions1415 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:19035@RTC19035.201650108».rule.agrees⟩

namespace «CA:19036@RTC19036.19933126»
def site := TaxLaw.StatutoryCases.«CA:19036@RTC19036.19933126»
theorem version : site.anchor = { key := "CA:19036@RTC19036.19933126", digest := "bd7bd992b528cb4684bef571cf962fd5d4d822797b663c5850a52a0b94091f34" } := rfl
def input : site.rule.Facts := (TaxLaw.CheckCalifornia.RTCPart.pit, TaxLaw.CheckCalifornia.Incident.interest)
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary "May assess and collect this charge as a deficiency despite contrary provisions"
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:19036@RTC19036.19933126»
theorem «CA:19036@RTC19036.19933126» : Checked TaxLaw.StatutoryCases.«CA:19036@RTC19036.19933126» Registered.positions1416 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:19036@RTC19036.19933126».rule.agrees⟩

namespace «CA:19043@RTC19043.20011912»
def site := TaxLaw.StatutoryCases.«CA:19043@RTC19043.20011912»
theorem version : site.anchor = { key := "CA:19043@RTC19043.20011912", digest := "6ae91bb930eb31dd293d492486564749b27549d5f533486156ac78adb29f8e39" } := rfl
def input : site.rule.Facts := { part := TaxLaw.CheckCalifornia.RTCPart.pit, current := { taxImposedBeforePrepayments := 8700, lastOriginalOrAmendedTaxBeforePrepayments := some 8000, priorDeficienciesAssessed := 100, priorDeficienciesCollectedWithoutAssessment := 200 }, repaymentsOldestFirst := [{ kind := TaxLaw.CheckCalifornia.Repayment.refund, recordAtRepayment := { taxImposedBeforePrepayments := 7300, lastOriginalOrAmendedTaxBeforePrepayments := some 8000, priorDeficienciesAssessed := 100, priorDeficienciesCollectedWithoutAssessment := 200 }, amountOnGroundOfTaxRedetermination := 1000 }, { kind := TaxLaw.CheckCalifornia.Repayment.credit, recordAtRepayment := { taxImposedBeforePrepayments := 7300, lastOriginalOrAmendedTaxBeforePrepayments := some 8000, priorDeficienciesAssessed := 100, priorDeficienciesCollectedWithoutAssessment := 200 }, amountOnGroundOfTaxRedetermination := 200 }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { rebatesCents := 1000, deficiencyCents := 1400 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:19043@RTC19043.20011912»
theorem «CA:19043@RTC19043.20011912» : Checked TaxLaw.StatutoryCases.«CA:19043@RTC19043.20011912» Registered.positions1421 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:19043@RTC19043.20011912».rule.agrees⟩

namespace «CA:19322@RTC19322.19933126»
def site := TaxLaw.StatutoryCases.«CA:19322@RTC19322.19933126»
theorem version : site.anchor = { key := "CA:19322@RTC19322.19933126", digest := "3c767f7cd331da90f72993d6ebba907c03a572be5af66528b26629d35ef952e1" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.income, kind := TaxLaw.CheckCalifornia.RequestKind.taxRefund, inWriting := true, identifiesSpecificGrounds := true, signature := TaxLaw.CheckCalifornia.Signature.claimant, classMembers := [] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ClaimForm.meetsThisSectionsForm)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:19322@RTC19322.19933126»
theorem «CA:19322@RTC19322.19933126» : Checked TaxLaw.StatutoryCases.«CA:19322@RTC19322.19933126» Registered.positions1602 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:19322@RTC19322.19933126».rule.agrees⟩

namespace «CA:19372@RTC19372.19933126»
def site := TaxLaw.StatutoryCases.«CA:19372@RTC19372.19933126»
theorem version : site.anchor = { key := "CA:19372@RTC19372.19933126", digest := "b5681e53bce6034bab5c8b2a978ed6711022731b70bd4271bbbdb68a7ac6fb1a" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.income, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.collectDelinquency, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralOrFTBCounselSacramento)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:19372@RTC19372.19933126»
theorem «CA:19372@RTC19372.19933126» : Checked TaxLaw.StatutoryCases.«CA:19372@RTC19372.19933126» Registered.positions1632 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:19372@RTC19372.19933126».rule.agrees⟩

namespace «CA:19373@RTC19373.19933126»
def site := TaxLaw.StatutoryCases.«CA:19373@RTC19373.19933126»
theorem version : site.anchor = { key := "CA:19373@RTC19373.19933126", digest := "6ab4659f2e408791156e839315bd6eca8b10d74cf1dcdbc32c0ce8fc57eb09f0" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.income, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.collectDelinquency, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.mayAttachUnderCCPTitle6point5Chapter5Without485010Showing)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:19373@RTC19373.19933126»
theorem «CA:19373@RTC19373.19933126» : Checked TaxLaw.StatutoryCases.«CA:19373@RTC19373.19933126» Registered.positions1633 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:19373@RTC19373.19933126».rule.agrees⟩

namespace «CA:19392@RTC19392.199760537»
def site := TaxLaw.StatutoryCases.«CA:19392@RTC19392.199760537»
theorem version : site.anchor = { key := "CA:19392@RTC19392.199760537", digest := "6fad2529fa9af105cd4a929252432ffc473450e22b1880178b5a796791e86542" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.income, judgmentForPlaintiff := true, judgmentAgainstFTB := true, rtcCauseOfAction := 0, awardedCents := 10000, status := TaxLaw.CheckCalifornia.TaxpayerStatus.normal, balances := [{ account := TaxLaw.CheckCalifornia.Account.income, category := TaxLaw.CheckCalifornia.DebtKind.otherTax, dueCents := 2000, payable := true }, { account := TaxLaw.CheckCalifornia.Account.income, category := TaxLaw.CheckCalifornia.DebtKind.interest, dueCents := 200, payable := true }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { creditFirstCents := 2200, refundBalanceCents := 7800, refundTo := TaxLaw.CheckCalifornia.TaxRecipient.taxpayer, thisSectionRequiresTreasurerOnControllerWarrant := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:19392@RTC19392.199760537»
theorem «CA:19392@RTC19392.199760537» : Checked TaxLaw.StatutoryCases.«CA:19392@RTC19392.199760537» Registered.positions1649 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:19392@RTC19392.199760537».rule.agrees⟩

namespace «CA:19412@RTC19412.19933126»
def site := TaxLaw.StatutoryCases.«CA:19412@RTC19412.19933126»
theorem version : site.anchor = { key := "CA:19412@RTC19412.19933126", digest := "25620117ca10cc329705a2316e50460aa568dbc39b9f57781c9d0468383f030b" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.income, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.trialInSacramento)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:19412@RTC19412.19933126»
theorem «CA:19412@RTC19412.19933126» : Checked TaxLaw.StatutoryCases.«CA:19412@RTC19412.19933126» Registered.positions1660 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:19412@RTC19412.19933126».rule.agrees⟩

namespace «CA:19413@RTC19413.19933126»
def site := TaxLaw.StatutoryCases.«CA:19413@RTC19413.19933126»
theorem version : site.anchor = { key := "CA:19413@RTC19413.19933126", digest := "20499ab0d8d02455ce389e807011e991de903510f04f7626977e5ed90147c894" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.income, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralOrFTBCounselMustProsecuteCivilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:19413@RTC19413.19933126»
theorem «CA:19413@RTC19413.19933126» : Checked TaxLaw.StatutoryCases.«CA:19413@RTC19413.19933126» Registered.positions1661 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:19413@RTC19413.19933126».rule.agrees⟩

namespace «CA:19850@RTC19850.20076061»
def site := TaxLaw.StatutoryCases.«CA:19850@RTC19850.20076061»
theorem version : site.anchor = { key := "CA:19850@RTC19850.20076061", digest := "fca5dff7378045710f006ec8e1d379268a37ea0bd57657243026dc42314c02b6" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC §19850 (this act)", designation := "Earned Income Tax Credit Information Act" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:19850@RTC19850.20076061»
theorem «CA:19850@RTC19850.20076061» : Checked TaxLaw.StatutoryCases.«CA:19850@RTC19850.20076061» Registered.positions1930 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:19850@RTC19850.20076061».rule.agrees⟩

namespace «CA:1@RTC1.1939154»
def site := TaxLaw.StatutoryCases.«CA:1@RTC1.1939154»
theorem version : site.anchor = { key := "CA:1@RTC1.1939154", digest := "2f488aefbba7a5de2d6f017d93f75d2af2613da18aa51eebc2f014b9ea9db2c2" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC §1 (this act)", designation := "Revenue and Taxation Code" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:1@RTC1.1939154»
theorem «CA:1@RTC1.1939154» : Checked TaxLaw.StatutoryCases.«CA:1@RTC1.1939154» Registered.positions1947 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:1@RTC1.1939154».rule.agrees⟩

namespace «CA:20501@RTC20501.197843»
def site := TaxLaw.StatutoryCases.«CA:20501@RTC20501.197843»
theorem version : site.anchor = { key := "CA:20501@RTC20501.197843", digest := "c6c46a1c2eddee19692c485af5b13a36bcdbbdee3ee0ad1549a7ed5e9ca5acb9" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 10.5, Chapter 1", designation := "Gonsalves-Deukmejian-Petris Senior Citizens Property Tax Assistance Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:20501@RTC20501.197843»
theorem «CA:20501@RTC20501.197843» : Checked TaxLaw.StatutoryCases.«CA:20501@RTC20501.197843» Registered.positions1970 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:20501@RTC20501.197843».rule.agrees⟩

namespace «CA:20581@RTC20581.198415782»
def site := TaxLaw.StatutoryCases.«CA:20581@RTC20581.198415782»
theorem version : site.anchor = { key := "CA:20581@RTC20581.198415782", digest := "0d30e9af7bb3d74744bbaa23a3731b9169fb2dbf036fe7071056ff2570e83c62" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 10.5, Chapter 2", designation := "Senior Citizens and Disabled Citizens Property Tax Postponement Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:20581@RTC20581.198415782»
theorem «CA:20581@RTC20581.198415782» : Checked TaxLaw.StatutoryCases.«CA:20581@RTC20581.198415782» Registered.positions1999 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:20581@RTC20581.198415782».rule.agrees⟩

namespace «CA:20625@RTC20625.197843»
def site := TaxLaw.StatutoryCases.«CA:20625@RTC20625.197843»
theorem version : site.anchor = { key := "CA:20625@RTC20625.197843", digest := "2d4246d3a2997e0a3c0a14989cdf34f9eab1acf66fb18fd71a9b5e4d0bbaca84" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 10.5, Chapter 3", designation := "Senior Citizens Tenant-Stockholder Property Tax Postponement Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:20625@RTC20625.197843»
theorem «CA:20625@RTC20625.197843» : Checked TaxLaw.StatutoryCases.«CA:20625@RTC20625.197843» Registered.positions2014 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:20625@RTC20625.197843».rule.agrees⟩

namespace «CA:20639@RTC20639.201889615»
def site := TaxLaw.StatutoryCases.«CA:20639@RTC20639.201889615»
theorem version : site.anchor = { key := "CA:20639@RTC20639.201889615", digest := "7de660916841ba53e1f90d971305cd1ca6e4c2159743ce448ad5af0d5e335ae7" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 10.5, Chapter 3.3", designation := "Senior Citizens Manufactured Home Property Tax Postponement Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:20639@RTC20639.201889615»
theorem «CA:20639@RTC20639.201889615» : Checked TaxLaw.StatutoryCases.«CA:20639@RTC20639.201889615» Registered.positions2039 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:20639@RTC20639.201889615».rule.agrees⟩

namespace «CA:20640@RTC20640.1978576»
def site := TaxLaw.StatutoryCases.«CA:20640@RTC20640.1978576»
theorem version : site.anchor = { key := "CA:20640@RTC20640.1978576", digest := "7f1114bce4937e4e14052dd2da576abbd31cb7417b8e7bce36956d0bf611e65a" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 10.5, Chapter 3.5", designation := "Senior Citizens Possessory Interest Holder Property Tax Postponement Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:20640@RTC20640.1978576»
theorem «CA:20640@RTC20640.1978576» : Checked TaxLaw.StatutoryCases.«CA:20640@RTC20640.1978576» Registered.positions2052 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:20640@RTC20640.1978576».rule.agrees⟩

namespace «CA:20800@RTC20800.20113693»
def site := TaxLaw.StatutoryCases.«CA:20800@RTC20800.20113693»
theorem version : site.anchor = { key := "CA:20800@RTC20800.20113693", digest := "6010acfbedf5757a83d3845832efb4652496da6c41dead6d6c105edf823d1133" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 10.6", designation := "County Deferred Property Tax Program for Senior Citizens and Disabled Citizens" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:20800@RTC20800.20113693»
theorem «CA:20800@RTC20800.20113693» : Checked TaxLaw.StatutoryCases.«CA:20800@RTC20800.20113693» Registered.positions2069 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:20800@RTC20800.20113693».rule.agrees⟩

namespace «CA:21001@RTC21001.198815732»
def site := TaxLaw.StatutoryCases.«CA:21001@RTC21001.198815732»
theorem version : site.anchor = { key := "CA:21001@RTC21001.198815732", digest := "6748d9c3ffbc33f1966ca39fa645ca85ebb8d4af5819af67835fe9b2fa4eb905" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 10.7", designation := "Katz-Harris Taxpayers’ Bill of Rights Act" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:21001@RTC21001.198815732»
theorem «CA:21001@RTC21001.198815732» : Checked TaxLaw.StatutoryCases.«CA:21001@RTC21001.198815732» Registered.positions2096 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:21001@RTC21001.198815732».rule.agrees⟩

namespace «CA:23001@RTC23001.200154322»
def site := TaxLaw.StatutoryCases.«CA:23001@RTC23001.200154322»
theorem version : site.anchor = { key := "CA:23001@RTC23001.200154322", digest := "988257976e40a1ae17a070ae1e0e5fd33b2cd5c7bb221b637b3a48c386e45249" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 11", designation := "Corporation Tax Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23001@RTC23001.200154322»
theorem «CA:23001@RTC23001.200154322» : Checked TaxLaw.StatutoryCases.«CA:23001@RTC23001.200154322» Registered.positions2318 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23001@RTC23001.200154322».rule.agrees⟩

namespace «CA:23049.1@RTC23049.1.199111743»
def site := TaxLaw.StatutoryCases.«CA:23049.1@RTC23049.1.199111743»
theorem version : site.anchor = { key := "CA:23049.1@RTC23049.1.199111743", digest := "138b20fd1bfe5762cc46416325f2ff910d1c6efb325ffe8077d0dd2d50c7d42d" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.corporation, reference := { number := "64", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.incorporatedWithStateModifications { number := "64", labels := [] } { year := 2025, month := 1, day := 1 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23049.1@RTC23049.1.199111743»
theorem «CA:23049.1@RTC23049.1.199111743» : Checked TaxLaw.StatutoryCases.«CA:23049.1@RTC23049.1.199111743» Registered.positions2356 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23049.1@RTC23049.1.199111743».rule.agrees⟩

namespace «CA:23049.2@RTC23049.2.199111744»
def site := TaxLaw.StatutoryCases.«CA:23049.2@RTC23049.2.199111744»
theorem version : site.anchor = { key := "CA:23049.2@RTC23049.2.199111744", digest := "9b248baff44045addc004240cf0acf1d1756a62e02c0f47d0600725a25023b54" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.corporation, reference := { number := "65", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.incorporatedWithStateModifications { number := "65", labels := [] } { year := 2025, month := 1, day := 1 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23049.2@RTC23049.2.199111744»
theorem «CA:23049.2@RTC23049.2.199111744» : Checked TaxLaw.StatutoryCases.«CA:23049.2@RTC23049.2.199111744» Registered.positions2357 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23049.2@RTC23049.2.199111744».rule.agrees⟩

namespace «CA:23051.5@RTC23051.5.202623633»
def site := TaxLaw.StatutoryCases.«CA:23051.5@RTC23051.5.202623633»
theorem version : site.anchor = { key := "CA:23051.5@RTC23051.5.202623633", digest := "b5442f92bce164dc03e698c206bdbdcbc0a8887699c08548404bf52fe9864b05" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConformity.Query.amendment { enactment := { year := 2025, month := 7, day := 4 }, reference := TaxLaw.Conform.Reference.ordinary, kind := TaxLaw.Conform.Kind.codified, expressTreatment := TaxLaw.Conform.Treatment.ordinary, yearBegins := { year := 2025, month := 1, day := 1 }, event := { year := 2025, month := 9, day := 30 }, operativePeriod := { clock := TaxLaw.CheckEffective.Clock.taxableYearBeginning, first := { year := 2025, month := 1, day := 1 }, before := none } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.ConstructionLaw.Reply.enacted (TaxLaw.Conform.Result.tooRecent))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23051.5@RTC23051.5.202623633»
theorem «CA:23051.5@RTC23051.5.202623633» : Checked TaxLaw.StatutoryCases.«CA:23051.5@RTC23051.5.202623633» Registered.positions2360 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23051.5@RTC23051.5.202623633».rule.agrees⟩

namespace «CA:23058@RTC23058.200086244»
def site := TaxLaw.StatutoryCases.«CA:23058@RTC23058.200086244»
theorem version : site.anchor = { key := "CA:23058@RTC23058.200086244", digest := "f7d17b537b12b82b1f5df484dd5b0233ff8d3677c865c45fe3118c8cfa5a1221" } := rfl
def input : site.rule.Facts := { partAffected := TaxLaw.CheckEffective.Part.corporation, change := TaxLaw.CheckEffective.Change.computation, provisionChanged := 23609, effective := { year := 2026, month := 9, day := 14 }, yearBegins := { year := 2025, month := 1, day := 1 }, event := { year := 2025, month := 10, day := 31 }, actProvides := TaxLaw.CheckEffective.Override.express { clock := TaxLaw.CheckEffective.Clock.taxableYearBeginning, first := { year := 2025, month := 1, day := 1 }, before := none } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special { period := { clock := TaxLaw.CheckEffective.Clock.taxableYearBeginning, first := { year := 2025, month := 1, day := 1 }, before := none }, reaches := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23058@RTC23058.200086244»
theorem «CA:23058@RTC23058.200086244» : Checked TaxLaw.StatutoryCases.«CA:23058@RTC23058.200086244» Registered.positions2369 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23058@RTC23058.200086244».rule.agrees⟩

namespace «CA:23101.5@RTC23101.5.199387737.5»
def site := TaxLaw.StatutoryCases.«CA:23101.5@RTC23101.5.199387737.5»
theorem version : site.anchor = { key := "CA:23101.5@RTC23101.5.199387737.5", digest := "dcf42402633cd3dd0454ada781b0e1e6bf6d9f7366ef0baadc0c4748906702ef" } := rfl
def input : site.rule.Facts := { corporation := { outsideUseBySelfOrAffiliateOnly := true, employeesAttendingSchoolOnly := false, otherActivities := false, applicant := { ordinaryProcurement := 100, outsidePlantConstructionOrModification := 12, dutiesLimitedToStatutoryProcurementOrAdvice := true }, otherUnitaryMembers := [{ ordinaryProcurement := 0, outsidePlantConstructionOrModification := 88, dutiesLimitedToStatutoryProcurementOrAdvice := true }], totalApplicantEmployeesInCA := 112 }, petitionFiled := true, determinationFTB := some { effective := { year := 2021, month := 2, day := 1 }, metCriteriaOnOrBefore19780101 := false, continuousComplianceSinceGrant := true, noChapter2Business := true, noChapter3Source := true }, asOf := { year := 2025, month := 12, day := 31 }, fiscalYearEnd := { year := 2025, month := 12, day := 31 } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { eligibleForDiscretionaryOrder := true, petitionFactsAndFurtherEvidenceWaive19542 := true, noChapter2Business := true, noChapter3Source := true, confirmFactsOrExplainBy := some { year := 2026, month := 3, day := 15 }, sellersAnnuallyReportAttributedCAEmployees := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23101.5@RTC23101.5.199387737.5»
theorem «CA:23101.5@RTC23101.5.199387737.5» : Checked TaxLaw.StatutoryCases.«CA:23101.5@RTC23101.5.199387737.5» Registered.positions2378 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23101.5@RTC23101.5.199387737.5».rule.agrees⟩

namespace «CA:23101@RTC23101.20123»
def site := TaxLaw.StatutoryCases.«CA:23101@RTC23101.20123»
theorem version : site.anchor = { key := "CA:23101@RTC23101.20123", digest := "f8fc0ad3ebe2556412752748f7b431f3936f770852329ebc650c7702836b4bcf" } := rfl
def input : site.rule.Facts := { organizedInCA := false, commerciallyDomiciledCA := false, activeCAForPecuniaryGain := false, incomePropertyPayrollCompleteAssigned25120Through25137 := true, amounts := [{ uniqueLot := 1, channel := TaxLaw.EnterpriseLaw.Owner.salesAgent, numerator := 1, denominator := 1, salesCents := { here := 75707001, total := 400000000 }, realAndTangiblePropertyCents := { here := 0, total := 0 }, compensationCents := { here := 0, total := 0 } }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { sales := { caDollarFraction := (75707001, 100), allDollarFraction := (4000000, 1), triggered := true }, property := { caDollarFraction := (0, 1), allDollarFraction := (0, 1), triggered := false }, compensation := { caDollarFraction := (0, 1), allDollarFraction := (0, 1), triggered := false }, doingUnder23101 := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23101@RTC23101.20123»
theorem «CA:23101@RTC23101.20123» : Checked TaxLaw.StatutoryCases.«CA:23101@RTC23101.20123» Registered.positions2379 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23101@RTC23101.20123».rule.agrees⟩

namespace «CA:23102@RTC23102.195172»
def site := TaxLaw.StatutoryCases.«CA:23102@RTC23102.195172»
theorem version : site.anchor = { key := "CA:23102@RTC23102.195172", digest := "63bcb74c233cc472eaab48da311ff3faf69facfab764f3f223993cb5071a77ca" } := rfl
def input : site.rule.Facts := { holdsOrFormedToHoldCorporateStockOrBonds := true, trades := false, onlyReceivesAndDisbursesDividendsOrInterest := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special true
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23102@RTC23102.195172»
theorem «CA:23102@RTC23102.195172» : Checked TaxLaw.StatutoryCases.«CA:23102@RTC23102.195172» Registered.positions2380 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23102@RTC23102.195172».rule.agrees⟩

namespace «CA:23104@RTC23104.200086245»
def site := TaxLaw.StatutoryCases.«CA:23104@RTC23104.200086245»
theorem version : site.anchor = { key := "CA:23104@RTC23104.200086245", digest := "ad0a4dcf79c5481254302944c5d58d7a57592210daf5b2e5918525ebaff1b893" } := rfl
def input : site.rule.Facts := { period := { first := { year := 2025, month := 10, day := 1 }, last := { year := 2026, month := 9, day := 30 } }, visits := { incorporatedHere := false, onlyActivityIRC513d3A := true, daysOrPortions := [{ year := 2025, month := 12, day := 31 }, { year := 2026, month := 1, day := 1 }, { year := 2026, month := 1, day := 1 }], groupIncludingSelf := [{ key := 1, grossReportableInCents := 500000 }, { key := 2, grossReportableInCents := 500000 }], daysAndGroup25105Complete := true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special true
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23104@RTC23104.200086245»
theorem «CA:23104@RTC23104.200086245» : Checked TaxLaw.StatutoryCases.«CA:23104@RTC23104.200086245» Registered.positions2381 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23104@RTC23104.200086245».rule.agrees⟩

namespace «CA:23113@RTC23113.1949557»
def site := TaxLaw.StatutoryCases.«CA:23113@RTC23113.1949557»
theorem version : site.anchor = { key := "CA:23113@RTC23113.1949557", digest := "d2119a9eaf6bb064264c80cca5679153d18f8d8408969cd0ae31ac5bb8ae6c5a" } := rfl
def input : site.rule.Facts := { year := { first := { year := 2025, month := 12, day := 17 }, last := { year := 2025, month := 12, day := 31 } }, nexus := { organizedInCA := true, commerciallyDomiciledCA := false, activeCAForPecuniaryGain := false, incomePropertyPayrollCompleteAssigned25120Through25137 := true, amounts := [] }, portfolio := none, exhibits := none, office := none }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special { actualDays := 15, taxCanAttachDespiteShortYear23113 := true, noChapter2Taxes23114 := true, taxableYearsUsedUnder23153eOrF1 := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23113@RTC23113.1949557»
theorem «CA:23113@RTC23113.1949557» : Checked TaxLaw.StatutoryCases.«CA:23113@RTC23113.1949557» Registered.positions2382 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23113@RTC23113.1949557».rule.agrees⟩

namespace «CA:23114@RTC23114.20034557»
def site := TaxLaw.StatutoryCases.«CA:23114@RTC23114.20034557»
theorem version : site.anchor = { key := "CA:23114@RTC23114.20034557", digest := "9b0dad4168bb380040ec75def21ec0bbe8901901219a2cf51b62a969a8d2af43" } := rfl
def input : site.rule.Facts := { year := { first := { year := 2025, month := 12, day := 17 }, last := { year := 2025, month := 12, day := 31 } }, nexus := { organizedInCA := true, commerciallyDomiciledCA := false, activeCAForPecuniaryGain := false, incomePropertyPayrollCompleteAssigned25120Through25137 := true, amounts := [] }, portfolio := none, exhibits := none, office := none }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special { actualDays := 15, taxCanAttachDespiteShortYear23113 := true, noChapter2Taxes23114 := true, taxableYearsUsedUnder23153eOrF1 := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23114@RTC23114.20034557»
theorem «CA:23114@RTC23114.20034557» : Checked TaxLaw.StatutoryCases.«CA:23114@RTC23114.20034557» Registered.positions2383 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23114@RTC23114.20034557».rule.agrees⟩

namespace «CA:23151.1@RTC23151.1.200086248»
def site := TaxLaw.StatutoryCases.«CA:23151.1@RTC23151.1.200086248»
theorem version : site.anchor = { key := "CA:23151.1@RTC23151.1.200086248", digest := "baf062751cf47e1a0d5cb8ac7b7c9389551eea8962b4b7a0c6af0d9fadb3f067" } := rfl
def input : site.rule.Facts := { minimum := { classification := TaxLaw.CheckCorporate.Classification.corporation, contact := { year := { first := { year := 2025, month := 1, day := 1 }, last := { year := 2025, month := 12, day := 31 } }, nexus := { organizedInCA := true, commerciallyDomiciledCA := false, activeCAForPecuniaryGain := true, incomePropertyPayrollCompleteAssigned25120Through25137 := true, amounts := [] }, portfolio := none, exhibits := none, office := none }, enrollments := [{ domestic := true, entered := { year := 2024, month := 12, day := 16 }, released := none, firstBusiness := some { year := 2025, month := 1, day := 1 }, ceasedBusiness := none }], priorPeriods := [{ period := { first := { year := 2024, month := 12, day := 16 }, last := { year := 2024, month := 12, day := 31 } }, operatedOtherThanRegistration := false }], creditUnion := false, cooperative := none, firstYearException := none, reorganizedSolelyToAvoidMinimum := false, principalBusinessAtFormation := TaxLaw.CheckCorporate.Mining.ordinary, oldDomestic1905bFiling := none, operatedAfterOldFiling := false, previousFinalReturn := none, armedForces := none }, industry := { bankUnder23039 := false, otherFinancialBusiness := false, principallyLeasesTangibleMovables := false, sUnder23801 := false }, lastIncomeRegime := TaxLaw.CheckCorporate.Basis.chapter2, californiaSourceIncome := true, currentNet := some { interstateTangibleSalesCents := 0, otherCents := 10000000, stateActivitiesByOrOnBehalf := [TaxLaw.CheckCorporate.Activity.additionalBusiness] }, lastCessation := none, dissolutionOrWithdrawal := none }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { measuredYear := TaxLaw.CheckCorporate.MeasureYear.current, chapter := TaxLaw.CheckCorporate.Basis.chapter2, calculation := { rateBasisPoints := 884, measuredIncomeCents := 10000000, annualFloorDollars := 800, measuredMillionthsOfDollar := 8840000000, chapterTaxBeforeCreditsMillionthsOfDollar := 8840000000 } }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23151.1@RTC23151.1.200086248»
theorem «CA:23151.1@RTC23151.1.200086248» : Checked TaxLaw.StatutoryCases.«CA:23151.1@RTC23151.1.200086248» Registered.positions2384 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23151.1@RTC23151.1.200086248».rule.agrees⟩

namespace «CA:23151.2@RTC23151.2.200086249»
def site := TaxLaw.StatutoryCases.«CA:23151.2@RTC23151.2.200086249»
theorem version : site.anchor = { key := "CA:23151.2@RTC23151.2.200086249", digest := "d29047ec85a5baf9520f727c1d6648231ba5b9c2ff400543ddb477984c808396" } := rfl
def input : site.rule.Facts := { minimum := { classification := TaxLaw.CheckCorporate.Classification.corporation, contact := { year := { first := { year := 2025, month := 1, day := 1 }, last := { year := 2025, month := 12, day := 31 } }, nexus := { organizedInCA := false, commerciallyDomiciledCA := false, activeCAForPecuniaryGain := false, incomePropertyPayrollCompleteAssigned25120Through25137 := true, amounts := [] }, portfolio := none, exhibits := none, office := none }, enrollments := [{ domestic := false, entered := { year := 2010, month := 7, day := 1 }, released := some { year := 2025, month := 5, day := 1 }, firstBusiness := some { year := 2010, month := 7, day := 1 }, ceasedBusiness := some { year := 2024, month := 11, day := 30 } }], priorPeriods := [{ period := { first := { year := 2024, month := 12, day := 16 }, last := { year := 2024, month := 12, day := 31 } }, operatedOtherThanRegistration := false }], creditUnion := false, cooperative := none, firstYearException := none, reorganizedSolelyToAvoidMinimum := false, principalBusinessAtFormation := TaxLaw.CheckCorporate.Mining.ordinary, oldDomestic1905bFiling := none, operatedAfterOldFiling := false, previousFinalReturn := none, armedForces := none }, industry := { bankUnder23039 := false, otherFinancialBusiness := false, principallyLeasesTangibleMovables := false, sUnder23801 := false }, lastIncomeRegime := TaxLaw.CheckCorporate.Basis.chapter2, californiaSourceIncome := false, currentNet := none, lastCessation := some { ceasedOn := { year := 2024, month := 11, day := 30 }, sourceIncomeAfterCessation := false, alreadyIncludedInTaxMeasure := false, cessationYearNetAfterAdjustmentsCents := some 2500000 }, dissolutionOrWithdrawal := some { certificate := TaxLaw.CompanyLife.Certificate.foreignWithdrawal, received := { year := 2025, month := 4, day := 25 }, filedBySecretary := some { year := 2025, month := 5, day := 1 } } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { measuredYear := TaxLaw.CheckCorporate.MeasureYear.alreadyEnded, chapter := TaxLaw.CheckCorporate.Basis.chapter2, calculation := { rateBasisPoints := 884, measuredIncomeCents := 2500000, annualFloorDollars := 800, measuredMillionthsOfDollar := 2210000000, chapterTaxBeforeCreditsMillionthsOfDollar := 2210000000 } }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23151.2@RTC23151.2.200086249»
theorem «CA:23151.2@RTC23151.2.200086249» : Checked TaxLaw.StatutoryCases.«CA:23151.2@RTC23151.2.200086249» Registered.positions2385 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23151.2@RTC23151.2.200086249».rule.agrees⟩

namespace «CA:23151@RTC23151.2015303484»
def site := TaxLaw.StatutoryCases.«CA:23151@RTC23151.2015303484»
theorem version : site.anchor = { key := "CA:23151@RTC23151.2015303484", digest := "9184bc261dff8b7bcca3ae10ae1ce340272f822e343b37c8a308f8c1c715c82f" } := rfl
def input : site.rule.Facts := { minimum := { classification := TaxLaw.CheckCorporate.Classification.corporation, contact := { year := { first := { year := 2025, month := 1, day := 1 }, last := { year := 2025, month := 12, day := 31 } }, nexus := { organizedInCA := true, commerciallyDomiciledCA := false, activeCAForPecuniaryGain := true, incomePropertyPayrollCompleteAssigned25120Through25137 := true, amounts := [] }, portfolio := none, exhibits := none, office := none }, enrollments := [{ domestic := true, entered := { year := 2024, month := 12, day := 16 }, released := none, firstBusiness := some { year := 2025, month := 1, day := 1 }, ceasedBusiness := none }], priorPeriods := [{ period := { first := { year := 2024, month := 12, day := 16 }, last := { year := 2024, month := 12, day := 31 } }, operatedOtherThanRegistration := false }], creditUnion := false, cooperative := none, firstYearException := none, reorganizedSolelyToAvoidMinimum := false, principalBusinessAtFormation := TaxLaw.CheckCorporate.Mining.ordinary, oldDomestic1905bFiling := none, operatedAfterOldFiling := false, previousFinalReturn := none, armedForces := none }, industry := { bankUnder23039 := false, otherFinancialBusiness := false, principallyLeasesTangibleMovables := false, sUnder23801 := false }, lastIncomeRegime := TaxLaw.CheckCorporate.Basis.chapter2, californiaSourceIncome := true, currentNet := some { interstateTangibleSalesCents := 0, otherCents := 10000000, stateActivitiesByOrOnBehalf := [TaxLaw.CheckCorporate.Activity.additionalBusiness] }, lastCessation := none, dissolutionOrWithdrawal := none }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { measuredYear := TaxLaw.CheckCorporate.MeasureYear.current, chapter := TaxLaw.CheckCorporate.Basis.chapter2, calculation := { rateBasisPoints := 884, measuredIncomeCents := 10000000, annualFloorDollars := 800, measuredMillionthsOfDollar := 8840000000, chapterTaxBeforeCreditsMillionthsOfDollar := 8840000000 } }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23151@RTC23151.2015303484»
theorem «CA:23151@RTC23151.2015303484» : Checked TaxLaw.StatutoryCases.«CA:23151@RTC23151.2015303484» Registered.positions2386 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23151@RTC23151.2015303484».rule.agrees⟩

namespace «CA:23153@RTC23153.20194212»
def site := TaxLaw.StatutoryCases.«CA:23153@RTC23153.20194212»
theorem version : site.anchor = { key := "CA:23153@RTC23153.20194212", digest := "15d7ad8faf2f46c501802effbcb9a1905ebb06356ea2f8a538617f46b6df68f9" } := rfl
def input : site.rule.Facts := { classification := TaxLaw.CheckCorporate.Classification.corporation, contact := { year := { first := { year := 2025, month := 1, day := 1 }, last := { year := 2025, month := 12, day := 31 } }, nexus := { organizedInCA := true, commerciallyDomiciledCA := false, activeCAForPecuniaryGain := true, incomePropertyPayrollCompleteAssigned25120Through25137 := true, amounts := [] }, portfolio := none, exhibits := none, office := none }, enrollments := [{ domestic := true, entered := { year := 2024, month := 12, day := 17 }, released := none, firstBusiness := some { year := 2025, month := 1, day := 1 }, ceasedBusiness := none }], priorPeriods := [{ period := { first := { year := 2024, month := 12, day := 17 }, last := { year := 2024, month := 12, day := 31 } }, operatedOtherThanRegistration := false }], creditUnion := false, cooperative := none, firstYearException := none, reorganizedSolelyToAvoidMinimum := false, principalBusinessAtFormation := TaxLaw.CheckCorporate.Mining.ordinary, oldDomestic1905bFiling := none, operatedAfterOldFiling := false, previousFinalReturn := none, armedForces := none }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special { annualDollars := 0, ceilingOnD1DollarsThisCalendarYear := 880, ftbMayRegulateDeployedReliefAndDefineCessation := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23153@RTC23153.20194212»
theorem «CA:23153@RTC23153.20194212» : Checked TaxLaw.StatutoryCases.«CA:23153@RTC23153.20194212» Registered.positions2387 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23153@RTC23153.20194212».rule.agrees⟩

namespace «CA:23154@RTC23154.199549817»
def site := TaxLaw.StatutoryCases.«CA:23154@RTC23154.199549817»
theorem version : site.anchor = { key := "CA:23154@RTC23154.199549817", digest := "2321ba4f4114e0bb3e5377dbaadbaf21a4e49b8ed28ede87a3f0c5a933ed6fb2" } := rfl
def input : site.rule.Facts := { year := { minimum := { classification := TaxLaw.CheckCorporate.Classification.corporation, contact := { year := { first := { year := 2025, month := 1, day := 1 }, last := { year := 2025, month := 12, day := 31 } }, nexus := { organizedInCA := true, commerciallyDomiciledCA := false, activeCAForPecuniaryGain := true, incomePropertyPayrollCompleteAssigned25120Through25137 := true, amounts := [] }, portfolio := none, exhibits := none, office := none }, enrollments := [{ domestic := true, entered := { year := 2024, month := 12, day := 16 }, released := none, firstBusiness := some { year := 2025, month := 1, day := 1 }, ceasedBusiness := none }], priorPeriods := [{ period := { first := { year := 2024, month := 12, day := 16 }, last := { year := 2024, month := 12, day := 31 } }, operatedOtherThanRegistration := false }], creditUnion := false, cooperative := none, firstYearException := none, reorganizedSolelyToAvoidMinimum := false, principalBusinessAtFormation := TaxLaw.CheckCorporate.Mining.ordinary, oldDomestic1905bFiling := none, operatedAfterOldFiling := false, previousFinalReturn := none, armedForces := none }, industry := { bankUnder23039 := false, otherFinancialBusiness := false, principallyLeasesTangibleMovables := false, sUnder23801 := false }, lastIncomeRegime := TaxLaw.CheckCorporate.Basis.chapter2, californiaSourceIncome := true, currentNet := some { interstateTangibleSalesCents := 0, otherCents := 10000000, stateActivitiesByOrOnBehalf := [TaxLaw.CheckCorporate.Activity.additionalBusiness] }, lastCessation := none, dissolutionOrWithdrawal := none }, subject := TaxLaw.Franchise.Charge.specialFranchiseRealty, specialFranchiseOwnedHeldOrUsed := true, realPropertyOtherwiseExempt := false, productiveActualRealtyAloneCents := 3200000, intangibleRightsValueCents := 800000 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.EnterpriseLaw.Interest.assessAnnuallyByBoardAsXIII19MayAssumeNecessaryIntangibles 3200000)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23154@RTC23154.199549817»
theorem «CA:23154@RTC23154.199549817» : Checked TaxLaw.StatutoryCases.«CA:23154@RTC23154.199549817» Registered.positions2388 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23154@RTC23154.199549817».rule.agrees⟩

namespace «CA:23155@RTC23155.1977552»
def site := TaxLaw.StatutoryCases.«CA:23155@RTC23155.1977552»
theorem version : site.anchor = { key := "CA:23155@RTC23155.1977552", digest := "e067a2d735c1eae436e6a8ea77864548c6e4bc81102963f5f9acf7f027d8d290" } := rfl
def input : site.rule.Facts := { posting := { atSection := TaxLaw.EnterpriseLaw.Venue.ordinary23151_1 "d", event := TaxLaw.EnterpriseLaw.EventKind.assessment, made := { year := 2025, month := 7, day := 1 }, tax := 94000, interest := 1200, penalties := 500 }, proper := TaxLaw.EnterpriseLaw.Venue.ordinary23151_1 "c" }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { atSection := TaxLaw.EnterpriseLaw.Venue.ordinary23151_1 "c", event := TaxLaw.EnterpriseLaw.EventKind.assessment, made := { year := 2025, month := 7, day := 1 }, tax := 94000, interest := 1200, penalties := 500 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23155@RTC23155.1977552»
theorem «CA:23155@RTC23155.1977552» : Checked TaxLaw.StatutoryCases.«CA:23155@RTC23155.1977552» Registered.positions2389 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23155@RTC23155.1977552».rule.agrees⟩

namespace «CA:23181@RTC23181.200086251»
def site := TaxLaw.StatutoryCases.«CA:23181@RTC23181.200086251»
theorem version : site.anchor = { key := "CA:23181@RTC23181.200086251", digest := "646b22cc63a9dc22d3146f22622632823cf36c4f191f980f95faa9bdebe524a8" } := rfl
def input : site.rule.Facts := { minimum := { classification := TaxLaw.CheckCorporate.Classification.corporation, contact := { year := { first := { year := 2025, month := 1, day := 1 }, last := { year := 2025, month := 12, day := 31 } }, nexus := { organizedInCA := true, commerciallyDomiciledCA := false, activeCAForPecuniaryGain := true, incomePropertyPayrollCompleteAssigned25120Through25137 := true, amounts := [] }, portfolio := none, exhibits := none, office := none }, enrollments := [{ domestic := true, entered := { year := 2024, month := 12, day := 16 }, released := none, firstBusiness := some { year := 2025, month := 1, day := 1 }, ceasedBusiness := none }], priorPeriods := [{ period := { first := { year := 2024, month := 12, day := 16 }, last := { year := 2024, month := 12, day := 31 } }, operatedOtherThanRegistration := false }], creditUnion := false, cooperative := none, firstYearException := none, reorganizedSolelyToAvoidMinimum := false, principalBusinessAtFormation := TaxLaw.CheckCorporate.Mining.ordinary, oldDomestic1905bFiling := none, operatedAfterOldFiling := false, previousFinalReturn := none, armedForces := none }, industry := { bankUnder23039 := true, otherFinancialBusiness := false, principallyLeasesTangibleMovables := false, sUnder23801 := false }, lastIncomeRegime := TaxLaw.CheckCorporate.Basis.chapter2, californiaSourceIncome := true, currentNet := some { interstateTangibleSalesCents := 0, otherCents := 10000000, stateActivitiesByOrOnBehalf := [TaxLaw.CheckCorporate.Activity.additionalBusiness] }, lastCessation := none, dissolutionOrWithdrawal := none }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { measuredYear := TaxLaw.CheckCorporate.MeasureYear.current, chapter := TaxLaw.CheckCorporate.Basis.chapter2, calculation := { rateBasisPoints := 1084, measuredIncomeCents := 10000000, annualFloorDollars := 800, measuredMillionthsOfDollar := 10840000000, chapterTaxBeforeCreditsMillionthsOfDollar := 10840000000 } }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23181@RTC23181.200086251»
theorem «CA:23181@RTC23181.200086251» : Checked TaxLaw.StatutoryCases.«CA:23181@RTC23181.200086251» Registered.positions2391 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23181@RTC23181.200086251».rule.agrees⟩

namespace «CA:23182@RTC23182.200154327»
def site := TaxLaw.StatutoryCases.«CA:23182@RTC23182.200154327»
theorem version : site.anchor = { key := "CA:23182@RTC23182.200154327", digest := "c8e77b1a0e7fcd4e7c941df6e448cb77582b0bcb9ef09195e166f51003f2940d" } := rfl
def input : site.rule.Facts := { year := { minimum := { classification := TaxLaw.CheckCorporate.Classification.corporation, contact := { year := { first := { year := 2025, month := 1, day := 1 }, last := { year := 2025, month := 12, day := 31 } }, nexus := { organizedInCA := true, commerciallyDomiciledCA := false, activeCAForPecuniaryGain := true, incomePropertyPayrollCompleteAssigned25120Through25137 := true, amounts := [] }, portfolio := none, exhibits := none, office := none }, enrollments := [{ domestic := true, entered := { year := 2024, month := 12, day := 16 }, released := none, firstBusiness := some { year := 2025, month := 1, day := 1 }, ceasedBusiness := none }], priorPeriods := [{ period := { first := { year := 2024, month := 12, day := 16 }, last := { year := 2024, month := 12, day := 31 } }, operatedOtherThanRegistration := false }], creditUnion := false, cooperative := none, firstYearException := none, reorganizedSolelyToAvoidMinimum := false, principalBusinessAtFormation := TaxLaw.CheckCorporate.Mining.ordinary, oldDomestic1905bFiling := none, operatedAfterOldFiling := false, previousFinalReturn := none, armedForces := none }, industry := { bankUnder23039 := true, otherFinancialBusiness := false, principallyLeasesTangibleMovables := false, sUnder23801 := false }, lastIncomeRegime := TaxLaw.CheckCorporate.Basis.chapter2, californiaSourceIncome := true, currentNet := some { interstateTangibleSalesCents := 0, otherCents := 10000000, stateActivitiesByOrOnBehalf := [TaxLaw.CheckCorporate.Activity.additionalBusiness] }, lastCessation := none, dissolutionOrWithdrawal := none }, stateCountyOrCityTaxOrLicense := true, otherImpost := TaxLaw.Franchise.Charge.salesOrUse }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary false
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23182@RTC23182.200154327»
theorem «CA:23182@RTC23182.200154327» : Checked TaxLaw.StatutoryCases.«CA:23182@RTC23182.200154327» Registered.positions2392 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23182@RTC23182.200154327».rule.agrees⟩

namespace «CA:23183.1@RTC23183.1.200086253»
def site := TaxLaw.StatutoryCases.«CA:23183.1@RTC23183.1.200086253»
theorem version : site.anchor = { key := "CA:23183.1@RTC23183.1.200086253", digest := "a451dfa865f438eb69e91beab6413c22b43ce4746c9c1a881d8e0050084c6095" } := rfl
def input : site.rule.Facts := { minimum := { classification := TaxLaw.CheckCorporate.Classification.corporation, contact := { year := { first := { year := 2025, month := 1, day := 1 }, last := { year := 2025, month := 12, day := 31 } }, nexus := { organizedInCA := true, commerciallyDomiciledCA := false, activeCAForPecuniaryGain := true, incomePropertyPayrollCompleteAssigned25120Through25137 := true, amounts := [] }, portfolio := none, exhibits := none, office := none }, enrollments := [{ domestic := true, entered := { year := 2024, month := 12, day := 16 }, released := none, firstBusiness := some { year := 2025, month := 1, day := 1 }, ceasedBusiness := none }], priorPeriods := [{ period := { first := { year := 2024, month := 12, day := 16 }, last := { year := 2024, month := 12, day := 31 } }, operatedOtherThanRegistration := false }], creditUnion := false, cooperative := none, firstYearException := none, reorganizedSolelyToAvoidMinimum := false, principalBusinessAtFormation := TaxLaw.CheckCorporate.Mining.ordinary, oldDomestic1905bFiling := none, operatedAfterOldFiling := false, previousFinalReturn := none, armedForces := none }, industry := { bankUnder23039 := false, otherFinancialBusiness := true, principallyLeasesTangibleMovables := false, sUnder23801 := false }, lastIncomeRegime := TaxLaw.CheckCorporate.Basis.chapter2, californiaSourceIncome := true, currentNet := some { interstateTangibleSalesCents := 0, otherCents := 10000000, stateActivitiesByOrOnBehalf := [TaxLaw.CheckCorporate.Activity.additionalBusiness] }, lastCessation := none, dissolutionOrWithdrawal := none }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { measuredYear := TaxLaw.CheckCorporate.MeasureYear.current, chapter := TaxLaw.CheckCorporate.Basis.chapter2, calculation := { rateBasisPoints := 1084, measuredIncomeCents := 10000000, annualFloorDollars := 800, measuredMillionthsOfDollar := 10840000000, chapterTaxBeforeCreditsMillionthsOfDollar := 10840000000 } }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23183.1@RTC23183.1.200086253»
theorem «CA:23183.1@RTC23183.1.200086253» : Checked TaxLaw.StatutoryCases.«CA:23183.1@RTC23183.1.200086253» Registered.positions2393 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23183.1@RTC23183.1.200086253».rule.agrees⟩

namespace «CA:23183.2@RTC23183.2.200086254»
def site := TaxLaw.StatutoryCases.«CA:23183.2@RTC23183.2.200086254»
theorem version : site.anchor = { key := "CA:23183.2@RTC23183.2.200086254", digest := "628ade8a1b9da6733f96ef6e0567389d9a788adc30528e46faacdb84a306d7bf" } := rfl
def input : site.rule.Facts := { minimum := { classification := TaxLaw.CheckCorporate.Classification.corporation, contact := { year := { first := { year := 2025, month := 1, day := 1 }, last := { year := 2025, month := 12, day := 31 } }, nexus := { organizedInCA := false, commerciallyDomiciledCA := false, activeCAForPecuniaryGain := false, incomePropertyPayrollCompleteAssigned25120Through25137 := true, amounts := [] }, portfolio := none, exhibits := none, office := none }, enrollments := [{ domestic := false, entered := { year := 2010, month := 7, day := 1 }, released := some { year := 2025, month := 5, day := 1 }, firstBusiness := some { year := 2010, month := 7, day := 1 }, ceasedBusiness := some { year := 2024, month := 11, day := 30 } }], priorPeriods := [{ period := { first := { year := 2024, month := 12, day := 16 }, last := { year := 2024, month := 12, day := 31 } }, operatedOtherThanRegistration := false }], creditUnion := false, cooperative := none, firstYearException := none, reorganizedSolelyToAvoidMinimum := false, principalBusinessAtFormation := TaxLaw.CheckCorporate.Mining.ordinary, oldDomestic1905bFiling := none, operatedAfterOldFiling := false, previousFinalReturn := none, armedForces := none }, industry := { bankUnder23039 := false, otherFinancialBusiness := true, principallyLeasesTangibleMovables := false, sUnder23801 := false }, lastIncomeRegime := TaxLaw.CheckCorporate.Basis.chapter2, californiaSourceIncome := false, currentNet := none, lastCessation := some { ceasedOn := { year := 2024, month := 11, day := 30 }, sourceIncomeAfterCessation := false, alreadyIncludedInTaxMeasure := false, cessationYearNetAfterAdjustmentsCents := some 2500000 }, dissolutionOrWithdrawal := some { certificate := TaxLaw.CompanyLife.Certificate.foreignWithdrawal, received := { year := 2025, month := 4, day := 25 }, filedBySecretary := some { year := 2025, month := 5, day := 1 } } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { measuredYear := TaxLaw.CheckCorporate.MeasureYear.alreadyEnded, chapter := TaxLaw.CheckCorporate.Basis.chapter2, calculation := { rateBasisPoints := 1084, measuredIncomeCents := 2500000, annualFloorDollars := 800, measuredMillionthsOfDollar := 2710000000, chapterTaxBeforeCreditsMillionthsOfDollar := 2710000000 } }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23183.2@RTC23183.2.200086254»
theorem «CA:23183.2@RTC23183.2.200086254» : Checked TaxLaw.StatutoryCases.«CA:23183.2@RTC23183.2.200086254» Registered.positions2394 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23183.2@RTC23183.2.200086254».rule.agrees⟩

namespace «CA:23183@RTC23183.200086252»
def site := TaxLaw.StatutoryCases.«CA:23183@RTC23183.200086252»
theorem version : site.anchor = { key := "CA:23183@RTC23183.200086252", digest := "f7fab112ba2f27e584227af78b00970cee6f849049d9ffc820a9504b0727378b" } := rfl
def input : site.rule.Facts := { minimum := { classification := TaxLaw.CheckCorporate.Classification.corporation, contact := { year := { first := { year := 2025, month := 1, day := 1 }, last := { year := 2025, month := 12, day := 31 } }, nexus := { organizedInCA := true, commerciallyDomiciledCA := false, activeCAForPecuniaryGain := true, incomePropertyPayrollCompleteAssigned25120Through25137 := true, amounts := [] }, portfolio := none, exhibits := none, office := none }, enrollments := [{ domestic := true, entered := { year := 2024, month := 12, day := 16 }, released := none, firstBusiness := some { year := 2025, month := 1, day := 1 }, ceasedBusiness := none }], priorPeriods := [{ period := { first := { year := 2024, month := 12, day := 16 }, last := { year := 2024, month := 12, day := 31 } }, operatedOtherThanRegistration := false }], creditUnion := false, cooperative := none, firstYearException := none, reorganizedSolelyToAvoidMinimum := false, principalBusinessAtFormation := TaxLaw.CheckCorporate.Mining.ordinary, oldDomestic1905bFiling := none, operatedAfterOldFiling := false, previousFinalReturn := none, armedForces := none }, industry := { bankUnder23039 := false, otherFinancialBusiness := true, principallyLeasesTangibleMovables := false, sUnder23801 := false }, lastIncomeRegime := TaxLaw.CheckCorporate.Basis.chapter2, californiaSourceIncome := true, currentNet := some { interstateTangibleSalesCents := 0, otherCents := 10000000, stateActivitiesByOrOnBehalf := [TaxLaw.CheckCorporate.Activity.additionalBusiness] }, lastCessation := none, dissolutionOrWithdrawal := none }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { measuredYear := TaxLaw.CheckCorporate.MeasureYear.current, chapter := TaxLaw.CheckCorporate.Basis.chapter2, calculation := { rateBasisPoints := 1084, measuredIncomeCents := 10000000, annualFloorDollars := 800, measuredMillionthsOfDollar := 10840000000, chapterTaxBeforeCreditsMillionthsOfDollar := 10840000000 } }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23183@RTC23183.200086252»
theorem «CA:23183@RTC23183.200086252» : Checked TaxLaw.StatutoryCases.«CA:23183@RTC23183.200086252» Registered.positions2395 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23183@RTC23183.200086252».rule.agrees⟩

namespace «CA:23186@RTC23186.200086255»
def site := TaxLaw.StatutoryCases.«CA:23186@RTC23186.200086255»
theorem version : site.anchor = { key := "CA:23186@RTC23186.200086255", digest := "0284c90a223c71fb453710a91832e272d6e6704ce0c7f5ff60017c73fe3c71c4" } := rfl
def input : site.rule.Facts := { bankUnder23039 := false, otherFinancialBusiness := true, principallyLeasesTangibleMovables := false, sUnder23801 := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { percentageInBasisPoints := 1084 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23186@RTC23186.200086255»
theorem «CA:23186@RTC23186.200086255» : Checked TaxLaw.StatutoryCases.«CA:23186@RTC23186.200086255» Registered.positions2396 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23186@RTC23186.200086255».rule.agrees⟩

namespace «CA:23187@RTC23187.1949557»
def site := TaxLaw.StatutoryCases.«CA:23187@RTC23187.1949557»
theorem version : site.anchor = { key := "CA:23187@RTC23187.1949557", digest := "650ee11c5e08c1085ae5db77264585a8561ca5c97c38148a3f0db000bb3a3e67" } := rfl
def input : site.rule.Facts := { year := { minimum := { classification := TaxLaw.CheckCorporate.Classification.corporation, contact := { year := { first := { year := 2025, month := 1, day := 1 }, last := { year := 2025, month := 12, day := 31 } }, nexus := { organizedInCA := true, commerciallyDomiciledCA := false, activeCAForPecuniaryGain := true, incomePropertyPayrollCompleteAssigned25120Through25137 := true, amounts := [] }, portfolio := none, exhibits := none, office := none }, enrollments := [{ domestic := true, entered := { year := 2024, month := 12, day := 16 }, released := none, firstBusiness := some { year := 2025, month := 1, day := 1 }, ceasedBusiness := none }], priorPeriods := [{ period := { first := { year := 2024, month := 12, day := 16 }, last := { year := 2024, month := 12, day := 31 } }, operatedOtherThanRegistration := false }], creditUnion := false, cooperative := none, firstYearException := none, reorganizedSolelyToAvoidMinimum := false, principalBusinessAtFormation := TaxLaw.CheckCorporate.Mining.ordinary, oldDomestic1905bFiling := none, operatedAfterOldFiling := false, previousFinalReturn := none, armedForces := none }, industry := { bankUnder23039 := true, otherFinancialBusiness := false, principallyLeasesTangibleMovables := false, sUnder23801 := false }, lastIncomeRegime := TaxLaw.CheckCorporate.Basis.chapter2, californiaSourceIncome := true, currentNet := some { interstateTangibleSalesCents := 0, otherCents := 10000000, stateActivitiesByOrOnBehalf := [TaxLaw.CheckCorporate.Activity.additionalBusiness] }, lastCessation := none, dissolutionOrWithdrawal := none }, askedOfficer := true, stateLocalCollectorReceivedRealOrPersonalPropertyTax := true, receipt := { description := "Lot", assessedValue := 8500000, rateNumerator := 1, rateDenominator := 100, paid := 85000, first := { year := 2025, month := 7, day := 1 }, last := { year := 2026, month := 6, day := 30 } } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { description := "Lot", assessedValue := 8500000, rateNumerator := 1, rateDenominator := 100, paid := 85000, first := { year := 2025, month := 7, day := 1 }, last := { year := 2026, month := 6, day := 30 } }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23187@RTC23187.1949557»
theorem «CA:23187@RTC23187.1949557» : Checked TaxLaw.StatutoryCases.«CA:23187@RTC23187.1949557» Registered.positions2397 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23187@RTC23187.1949557».rule.agrees⟩

namespace «CA:23188@RTC23188.20004153»
def site := TaxLaw.StatutoryCases.«CA:23188@RTC23188.20004153»
theorem version : site.anchor = { key := "CA:23188@RTC23188.20004153", digest := "1fb3d5e7b1b99215d0346eeb81bf1d066e641170f751e7a862f926446e81ae8c" } := rfl
def input : site.rule.Facts := { posting := { atSection := TaxLaw.EnterpriseLaw.Venue.bank23181 "a", event := TaxLaw.EnterpriseLaw.EventKind.assessment, made := { year := 2025, month := 7, day := 1 }, tax := 94000, interest := 1200, penalties := 500 }, proper := TaxLaw.EnterpriseLaw.Venue.bank23181 "f" }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { atSection := TaxLaw.EnterpriseLaw.Venue.bank23181 "f", event := TaxLaw.EnterpriseLaw.EventKind.assessment, made := { year := 2025, month := 7, day := 1 }, tax := 94000, interest := 1200, penalties := 500 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23188@RTC23188.20004153»
theorem «CA:23188@RTC23188.20004153» : Checked TaxLaw.StatutoryCases.«CA:23188@RTC23188.20004153» Registered.positions2398 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23188@RTC23188.20004153».rule.agrees⟩

namespace «CA:23224.5@RTC23224.5.1977552»
def site := TaxLaw.StatutoryCases.«CA:23224.5@RTC23224.5.1977552»
theorem version : site.anchor = { key := "CA:23224.5@RTC23224.5.1977552", digest := "168404c6b67518f904db5f06da13f24fc20c8041a95613a8572bc0160d88b519" } := rfl
def input : site.rule.Facts := { minimum := { classification := TaxLaw.CheckCorporate.Classification.corporation, contact := { year := { first := { year := 2025, month := 1, day := 1 }, last := { year := 2025, month := 12, day := 31 } }, nexus := { organizedInCA := false, commerciallyDomiciledCA := false, activeCAForPecuniaryGain := true, incomePropertyPayrollCompleteAssigned25120Through25137 := true, amounts := [] }, portfolio := none, exhibits := none, office := none }, enrollments := [], priorPeriods := [{ period := { first := { year := 2024, month := 12, day := 16 }, last := { year := 2024, month := 12, day := 31 } }, operatedOtherThanRegistration := false }], creditUnion := false, cooperative := none, firstYearException := none, reorganizedSolelyToAvoidMinimum := false, principalBusinessAtFormation := TaxLaw.CheckCorporate.Mining.ordinary, oldDomestic1905bFiling := none, operatedAfterOldFiling := false, previousFinalReturn := none, armedForces := none }, industry := { bankUnder23039 := false, otherFinancialBusiness := false, principallyLeasesTangibleMovables := false, sUnder23801 := false }, lastIncomeRegime := TaxLaw.CheckCorporate.Basis.chapter3, californiaSourceIncome := true, currentNet := some { interstateTangibleSalesCents := 0, otherCents := 100000, stateActivitiesByOrOnBehalf := [] }, lastCessation := none, dissolutionOrWithdrawal := none }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { entireChangeYear := TaxLaw.CheckCorporate.Basis.chapter3, afterChange := TaxLaw.CheckCorporate.Basis.chapter2, firstSubsequentYearIsCommencement23151_1Or23183_1 := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23224.5@RTC23224.5.1977552»
theorem «CA:23224.5@RTC23224.5.1977552» : Checked TaxLaw.StatutoryCases.«CA:23224.5@RTC23224.5.1977552» Registered.positions2408 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23224.5@RTC23224.5.1977552».rule.agrees⟩

namespace «CA:23331@RTC23331.2022617131»
def site := TaxLaw.StatutoryCases.«CA:23331@RTC23331.2022617131»
theorem version : site.anchor = { key := "CA:23331@RTC23331.2022617131", digest := "c6dd5a35c371d6cd5509d4311717d15d3367a038c3bae8a91d3475515f661f25" } := rfl
def input : site.rule.Facts := { certificate := TaxLaw.CompanyLife.Certificate.foreignWithdrawal, received := { year := 2025, month := 12, day := 15 }, filedBySecretary := some { year := 2025, month := 12, day := 29 } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { dayUnder23331a := some { year := 2025, month := 12, day := 29 }, responseBy := { year := 2026, month := 1, day := 5 }, informationProgramAndFormsRecommendCertifiedReturnReceiptIfMailed := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23331@RTC23331.2022617131»
theorem «CA:23331@RTC23331.2022617131» : Checked TaxLaw.StatutoryCases.«CA:23331@RTC23331.2022617131» Registered.positions2438 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23331@RTC23331.2022617131».rule.agrees⟩

namespace «CA:23455.5@RTC23455.5.199832264»
def site := TaxLaw.StatutoryCases.«CA:23455.5@RTC23455.5.199832264»
theorem version : site.anchor = { key := "CA:23455.5@RTC23455.5.199832264", digest := "e37d6d0b746b457c27b5e185f6ba502fad39c15f0a39c439bbf8e49008c4e7ab" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.corporation, reference := { number := "55", labels := ["e"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "55", labels := ["e"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23455.5@RTC23455.5.199832264»
theorem «CA:23455.5@RTC23455.5.199832264» : Checked TaxLaw.StatutoryCases.«CA:23455.5@RTC23455.5.199832264» Registered.positions2450 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23455.5@RTC23455.5.199832264».rule.agrees⟩

namespace «CA:23456.5@RTC23456.5.202523182»
def site := TaxLaw.StatutoryCases.«CA:23456.5@RTC23456.5.202523182»
theorem version : site.anchor = { key := "CA:23456.5@RTC23456.5.202523182", digest := "dee875e56c332fc9ab33784aba1329da36d8edb184a819ca5c4dd33aa1e62782" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.corporation, reference := { number := "56A", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "56A", labels := [] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23456.5@RTC23456.5.202523182»
theorem «CA:23456.5@RTC23456.5.202523182» : Checked TaxLaw.StatutoryCases.«CA:23456.5@RTC23456.5.202523182» Registered.positions2452 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23456.5@RTC23456.5.202523182».rule.agrees⟩

namespace «CA:23501@RTC23501.199760573»
def site := TaxLaw.StatutoryCases.«CA:23501@RTC23501.199760573»
theorem version : site.anchor = { key := "CA:23501@RTC23501.199760573", digest := "517ba0e28a3795e424dd47ba47c33f74c29235f0403a8c1fe686252c3d590afd" } := rfl
def input : site.rule.Facts := { minimum := { classification := TaxLaw.CheckCorporate.Classification.corporation, contact := { year := { first := { year := 2025, month := 1, day := 1 }, last := { year := 2025, month := 12, day := 31 } }, nexus := { organizedInCA := false, commerciallyDomiciledCA := false, activeCAForPecuniaryGain := false, incomePropertyPayrollCompleteAssigned25120Through25137 := true, amounts := [] }, portfolio := none, exhibits := none, office := none }, enrollments := [], priorPeriods := [{ period := { first := { year := 2024, month := 12, day := 16 }, last := { year := 2024, month := 12, day := 31 } }, operatedOtherThanRegistration := false }], creditUnion := false, cooperative := none, firstYearException := none, reorganizedSolelyToAvoidMinimum := false, principalBusinessAtFormation := TaxLaw.CheckCorporate.Mining.ordinary, oldDomestic1905bFiling := none, operatedAfterOldFiling := false, previousFinalReturn := none, armedForces := none }, industry := { bankUnder23039 := false, otherFinancialBusiness := false, principallyLeasesTangibleMovables := false, sUnder23801 := false }, lastIncomeRegime := TaxLaw.CheckCorporate.Basis.chapter3, californiaSourceIncome := true, currentNet := some { interstateTangibleSalesCents := 0, otherCents := 100000, stateActivitiesByOrOnBehalf := [] }, lastCessation := none, dissolutionOrWithdrawal := none }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { measuredYear := TaxLaw.CheckCorporate.MeasureYear.current, chapter := TaxLaw.CheckCorporate.Basis.chapter3, calculation := { rateBasisPoints := 884, measuredIncomeCents := 100000, annualFloorDollars := 0, measuredMillionthsOfDollar := 88400000, chapterTaxBeforeCreditsMillionthsOfDollar := 88400000 } }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23501@RTC23501.199760573»
theorem «CA:23501@RTC23501.199760573» : Checked TaxLaw.StatutoryCases.«CA:23501@RTC23501.199760573» Registered.positions2457 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23501@RTC23501.199760573».rule.agrees⟩

namespace «CA:23503@RTC23503.1949557»
def site := TaxLaw.StatutoryCases.«CA:23503@RTC23503.1949557»
theorem version : site.anchor = { key := "CA:23503@RTC23503.1949557", digest := "51f0cedd6be2cce1cba6594661f172a9841cf2f480d3694cdfc76ab34d9d9a78" } := rfl
def input : site.rule.Facts := TaxLaw.CheckCorporate.OffsetFacts.calculation { chapter3 := { number := 11, taxpayer := 8, period := { first := { year := 2025, month := 1, day := 1 }, last := { year := 2025, month := 12, day := 31 } }, taxMillionthsOfDollar := 1060800000 }, chapter2 := [{ number := 23, taxpayer := 8, period := { first := { year := 2025, month := 1, day := 1 }, last := { year := 2025, month := 12, day := 31 } }, taxMillionthsOfDollar := 800000000 }, { number := 35, taxpayer := 1, period := { first := { year := 2025, month := 1, day := 1 }, last := { year := 2025, month := 12, day := 31 } }, taxMillionthsOfDollar := 600000000 }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCorporate.OffsetEffect.afterOffset 800000000 260800000)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23503@RTC23503.1949557»
theorem «CA:23503@RTC23503.1949557» : Checked TaxLaw.StatutoryCases.«CA:23503@RTC23503.1949557» Registered.positions2458 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23503@RTC23503.1949557».rule.agrees⟩

namespace «CA:23504@RTC23504.19711304»
def site := TaxLaw.StatutoryCases.«CA:23504@RTC23504.19711304»
theorem version : site.anchor = { key := "CA:23504@RTC23504.19711304", digest := "c3fe34746fa774d4e2d4a46d151049d11f6780cd7b90e2ddef37d9d160a79876" } := rfl
def input : site.rule.Facts := { minimum := { classification := TaxLaw.CheckCorporate.Classification.corporation, contact := { year := { first := { year := 2025, month := 1, day := 1 }, last := { year := 2025, month := 12, day := 31 } }, nexus := { organizedInCA := false, commerciallyDomiciledCA := false, activeCAForPecuniaryGain := false, incomePropertyPayrollCompleteAssigned25120Through25137 := true, amounts := [] }, portfolio := none, exhibits := none, office := none }, enrollments := [], priorPeriods := [{ period := { first := { year := 2024, month := 12, day := 16 }, last := { year := 2024, month := 12, day := 31 } }, operatedOtherThanRegistration := false }], creditUnion := false, cooperative := none, firstYearException := none, reorganizedSolelyToAvoidMinimum := false, principalBusinessAtFormation := TaxLaw.CheckCorporate.Mining.ordinary, oldDomestic1905bFiling := none, operatedAfterOldFiling := false, previousFinalReturn := none, armedForces := none }, industry := { bankUnder23039 := false, otherFinancialBusiness := false, principallyLeasesTangibleMovables := false, sUnder23801 := false }, lastIncomeRegime := TaxLaw.CheckCorporate.Basis.chapter2, californiaSourceIncome := true, currentNet := some { interstateTangibleSalesCents := 0, otherCents := 100000, stateActivitiesByOrOnBehalf := [] }, lastCessation := none, dissolutionOrWithdrawal := none }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { entireChangeYear := TaxLaw.CheckCorporate.Basis.chapter2, afterChange := TaxLaw.CheckCorporate.Basis.chapter3, firstSubsequentYearIsCommencement23151_1Or23183_1 := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:23504@RTC23504.19711304»
theorem «CA:23504@RTC23504.19711304» : Checked TaxLaw.StatutoryCases.«CA:23504@RTC23504.19711304» Registered.positions2459 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:23504@RTC23504.19711304».rule.agrees⟩

namespace «CA:24308.10@RTC24308.10.20262612»
def site := TaxLaw.StatutoryCases.«CA:24308.10@RTC24308.10.20262612»
theorem version : site.anchor = { key := "CA:24308.10@RTC24308.10.20262612", digest := "ae8176e86dfa29ad5b9c0fba2379e5462700e55f9d02d299a34666e43b4a3120" } := rfl
def input : site.rule.Facts := TaxLaw.CheckWildfire.Question.hardening { activity := TaxLaw.ExclusionLaw.HardeningWork.fuelModification, taxYear := 2025, authority := TaxLaw.ExclusionLaw.FireProgram.publicResources91510, ownsTarget := true, reducesRiskToResidentialStructureOrContents := false, eligibleActivityFinancialAssistanceReceived := 2500 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckWildfire.Answer.excluded 2500)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:24308.10@RTC24308.10.20262612»
theorem «CA:24308.10@RTC24308.10.20262612» : Checked TaxLaw.StatutoryCases.«CA:24308.10@RTC24308.10.20262612» Registered.positions2587 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:24308.10@RTC24308.10.20262612».rule.agrees⟩

namespace «CA:24309.1@RTC24309.1.20228413»
def site := TaxLaw.StatutoryCases.«CA:24309.1@RTC24309.1.20228413»
theorem version : site.anchor = { key := "CA:24309.1@RTC24309.1.20228413", digest := "f25c893f9e8ff7a74a32b978cb14956e2091b1f02e62d697089b3c36255d4a37" } := rfl
def input : site.rule.Facts := TaxLaw.CheckWildfire.Question.payment { taxYear := 2025, incident := TaxLaw.Disaster.Incident.woolsey2018, applicableCounty := "Ventura", relatesToCAFire := true, governorEmergencyOrStaffordEmergencyOrMajor := true, inDamagedArea := true, ownershipOfRealProperty := true, residence := false, placeOfBusiness := false, expensesIncurred := true, expensesPaid := true, source := TaxLaw.Disaster.Origin.southernCaliforniaEdison, amount := 30000 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckWildfire.Answer.eligibility { excluded := 30000, requiredInformation := TaxLaw.Disaster.Documentation.woolseyCorporateDocumentationTextNeedsReview, specialOneYearWindowForPreenactmentBarredRefunds := true, repealStamp := 20271201 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:24309.1@RTC24309.1.20228413»
theorem «CA:24309.1@RTC24309.1.20228413» : Checked TaxLaw.StatutoryCases.«CA:24309.1@RTC24309.1.20228413» Registered.positions2599 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:24309.1@RTC24309.1.20228413».rule.agrees⟩

namespace «CA:24309.2@RTC24309.2.20251122»
def site := TaxLaw.StatutoryCases.«CA:24309.2@RTC24309.2.20251122»
theorem version : site.anchor = { key := "CA:24309.2@RTC24309.2.20251122", digest := "79bb28725ba0a243ebf10c13dd7778d1260fab61517084068aca08609143d595" } := rfl
def input : site.rule.Facts := TaxLaw.CheckWildfire.Question.payment { taxYear := 2025, incident := TaxLaw.Disaster.Incident.other, applicableCounty := "Los Angeles", relatesToCAFire := true, governorEmergencyOrStaffordEmergencyOrMajor := true, inDamagedArea := true, ownershipOfRealProperty := true, residence := false, placeOfBusiness := false, expensesIncurred := true, expensesPaid := true, source := TaxLaw.Disaster.Origin.otherSettlement, amount := 30000 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckWildfire.Answer.eligibility { excluded := 30000, requiredInformation := TaxLaw.Disaster.Documentation.prescribedSettlementProofToFTBOrClaimantAndTaxpayerMustProvideInformationOnRequest, specialOneYearWindowForPreenactmentBarredRefunds := false, repealStamp := 20301201 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:24309.2@RTC24309.2.20251122»
theorem «CA:24309.2@RTC24309.2.20251122» : Checked TaxLaw.StatutoryCases.«CA:24309.2@RTC24309.2.20251122» Registered.positions2600 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:24309.2@RTC24309.2.20251122».rule.agrees⟩

namespace «CA:24309.3@RTC24309.3.20227493»
def site := TaxLaw.StatutoryCases.«CA:24309.3@RTC24309.3.20227493»
theorem version : site.anchor = { key := "CA:24309.3@RTC24309.3.20227493", digest := "cbb78cead83bbeacad75df83fc3a73871c9b7868a4dffda5385bc21012a9c028" } := rfl
def input : site.rule.Facts := TaxLaw.CheckWildfire.Question.payment { taxYear := 2025, incident := TaxLaw.Disaster.Incident.camp2018, applicableCounty := "Butte", relatesToCAFire := true, governorEmergencyOrStaffordEmergencyOrMajor := true, inDamagedArea := true, ownershipOfRealProperty := true, residence := false, placeOfBusiness := false, expensesIncurred := true, expensesPaid := true, source := TaxLaw.Disaster.Origin.fireVictimsTrust8053, amount := 30000 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckWildfire.Answer.eligibility { excluded := 30000, requiredInformation := TaxLaw.Disaster.Documentation.annualListToFTBOnRequest, specialOneYearWindowForPreenactmentBarredRefunds := true, repealStamp := 20280101 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:24309.3@RTC24309.3.20227493»
theorem «CA:24309.3@RTC24309.3.20227493» : Checked TaxLaw.StatutoryCases.«CA:24309.3@RTC24309.3.20227493» Registered.positions2601 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:24309.3@RTC24309.3.20227493».rule.agrees⟩

namespace «CA:24309.6@RTC24309.6.20235513»
def site := TaxLaw.StatutoryCases.«CA:24309.6@RTC24309.6.20235513»
theorem version : site.anchor = { key := "CA:24309.6@RTC24309.6.20235513", digest := "b34498b9cbbed45e4e508cd7cb45ebf999c8aad65bb8c83d18d6af81962e5841" } := rfl
def input : site.rule.Facts := TaxLaw.CheckWildfire.Question.payment { taxYear := 2025, incident := TaxLaw.Disaster.Incident.kincade2019, applicableCounty := "Sonoma", relatesToCAFire := true, governorEmergencyOrStaffordEmergencyOrMajor := true, inDamagedArea := true, ownershipOfRealProperty := true, residence := false, placeOfBusiness := false, expensesIncurred := true, expensesPaid := true, source := TaxLaw.Disaster.Origin.pgeOrSubsidiary, amount := 30000 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckWildfire.Answer.eligibility { excluded := 30000, requiredInformation := TaxLaw.Disaster.Documentation.prescribedSettlementProofToFTBOnRequest, specialOneYearWindowForPreenactmentBarredRefunds := false, repealStamp := 20281201 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:24309.6@RTC24309.6.20235513»
theorem «CA:24309.6@RTC24309.6.20235513» : Checked TaxLaw.StatutoryCases.«CA:24309.6@RTC24309.6.20235513» Registered.positions2603 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:24309.6@RTC24309.6.20235513».rule.agrees⟩

namespace «CA:24309.7@RTC24309.7.20235514»
def site := TaxLaw.StatutoryCases.«CA:24309.7@RTC24309.7.20235514»
theorem version : site.anchor = { key := "CA:24309.7@RTC24309.7.20235514", digest := "583a7c8fe0b47144c306f5835007ceeb3c5b281cd5381c7334b28cf46aba35bc" } := rfl
def input : site.rule.Facts := TaxLaw.CheckWildfire.Question.payment { taxYear := 2025, incident := TaxLaw.Disaster.Incident.zogg2020, applicableCounty := "Tehama", relatesToCAFire := true, governorEmergencyOrStaffordEmergencyOrMajor := true, inDamagedArea := true, ownershipOfRealProperty := true, residence := false, placeOfBusiness := false, expensesIncurred := true, expensesPaid := true, source := TaxLaw.Disaster.Origin.pgeOrSubsidiary, amount := 30000 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckWildfire.Answer.eligibility { excluded := 30000, requiredInformation := TaxLaw.Disaster.Documentation.prescribedSettlementProofToFTBOnRequest, specialOneYearWindowForPreenactmentBarredRefunds := false, repealStamp := 20281201 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:24309.7@RTC24309.7.20235514»
theorem «CA:24309.7@RTC24309.7.20235514» : Checked TaxLaw.StatutoryCases.«CA:24309.7@RTC24309.7.20235514» Registered.positions2604 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:24309.7@RTC24309.7.20235514».rule.agrees⟩

namespace «CA:24327@RTC24327.199695248»
def site := TaxLaw.StatutoryCases.«CA:24327@RTC24327.199695248»
theorem version : site.anchor = { key := "CA:24327@RTC24327.199695248", digest := "38ab399825ceb1af889d018824f65cca9c88c6ce9b75574b94ffd48a0212567f" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.corporation, reference := { number := "892", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.incorporatedWithStateModifications { number := "892", labels := [] } { year := 2025, month := 1, day := 1 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:24327@RTC24327.199695248»
theorem «CA:24327@RTC24327.199695248» : Checked TaxLaw.StatutoryCases.«CA:24327@RTC24327.199695248» Registered.positions2620 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:24327@RTC24327.199695248».rule.agrees⟩

namespace «CA:24343.7@RTC24343.7.20023548»
def site := TaxLaw.StatutoryCases.«CA:24343.7@RTC24343.7.20023548»
theorem version : site.anchor = { key := "CA:24343.7@RTC24343.7.20023548", digest := "ac3ab0d7e16149f33b4e19e3c05776d4b3e977371c8a218acb1a67529fc01a6c" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.corporation, reference := { number := "162", labels := ["k", "2", "A", "ii"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "162", labels := ["k", "2", "A", "ii"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:24343.7@RTC24343.7.20023548»
theorem «CA:24343.7@RTC24343.7.20023548» : Checked TaxLaw.StatutoryCases.«CA:24343.7@RTC24343.7.20023548» Registered.positions2627 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:24343.7@RTC24343.7.20023548».rule.agrees⟩

namespace «CA:24355.5@RTC24355.5.202623635»
def site := TaxLaw.StatutoryCases.«CA:24355.5@RTC24355.5.202623635»
theorem version : site.anchor = { key := "CA:24355.5@RTC24355.5.202623635", digest := "32e0ba072cdfd84a15bc344958cbe227411784ab36f712e4f8057818cc3b2639" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.corporation, reference := { number := "197", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.incorporatedWithStateModifications { number := "197", labels := [] } { year := 2025, month := 1, day := 1 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:24355.5@RTC24355.5.202623635»
theorem «CA:24355.5@RTC24355.5.202623635» : Checked TaxLaw.StatutoryCases.«CA:24355.5@RTC24355.5.202623635» Registered.positions2663 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:24355.5@RTC24355.5.202623635».rule.agrees⟩

namespace «CA:24373@RTC24373.19891352111»
def site := TaxLaw.StatutoryCases.«CA:24373@RTC24373.19891352111»
theorem version : site.anchor = { key := "CA:24373@RTC24373.19891352111", digest := "96f2f0e993d003d5b866eb98c7969327cbd0463d58ac02840a75311c4f4fa39b" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.corporation, reference := { number := "178", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.incorporatedWithStateModifications { number := "178", labels := [] } { year := 2025, month := 1, day := 1 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:24373@RTC24373.19891352111»
theorem «CA:24373@RTC24373.19891352111» : Checked TaxLaw.StatutoryCases.«CA:24373@RTC24373.19891352111» Registered.positions2694 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:24373@RTC24373.19891352111».rule.agrees⟩

namespace «CA:24428@RTC24428.2025231100»
def site := TaxLaw.StatutoryCases.«CA:24428@RTC24428.2025231100»
theorem version : site.anchor = { key := "CA:24428@RTC24428.2025231100", digest := "2ffe1e24ac4a94bc1d31f460a87594814dcc65a50077fbfc308b532fd95e29c1" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.corporation, reference := { number := "267A", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.incorporatedWithStateModifications { number := "267A", labels := [] } { year := 2025, month := 1, day := 1 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:24428@RTC24428.2025231100»
theorem «CA:24428@RTC24428.2025231100» : Checked TaxLaw.StatutoryCases.«CA:24428@RTC24428.2025231100» Registered.positions2730 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:24428@RTC24428.2025231100».rule.agrees⟩

namespace «CA:24456@RTC24456.199111782»
def site := TaxLaw.StatutoryCases.«CA:24456@RTC24456.199111782»
theorem version : site.anchor = { key := "CA:24456@RTC24456.199111782", digest := "3678cab0a432343e36e9fc84973dd4ea255dd9209cd152f908dbf9e5c8e7c85d" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.corporation, reference := { number := "306", labels := ["f"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "306", labels := ["f"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:24456@RTC24456.199111782»
theorem «CA:24456@RTC24456.199111782» : Checked TaxLaw.StatutoryCases.«CA:24456@RTC24456.199111782» Registered.positions2755 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:24456@RTC24456.199111782».rule.agrees⟩

namespace «CA:24457@RTC24457.2025231104»
def site := TaxLaw.StatutoryCases.«CA:24457@RTC24457.2025231104»
theorem version : site.anchor = { key := "CA:24457@RTC24457.2025231104", digest := "a2dc8c133df1f14464e8fc65f02c625c45877d029f0aadf1daf9efe118dd566a" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.corporation, reference := { number := "312", labels := ["k", "3", "B", "ii"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "312", labels := ["k", "3", "B", "ii"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:24457@RTC24457.2025231104»
theorem «CA:24457@RTC24457.2025231104» : Checked TaxLaw.StatutoryCases.«CA:24457@RTC24457.2025231104» Registered.positions2756 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:24457@RTC24457.2025231104».rule.agrees⟩

namespace «CA:24471.5@RTC24471.5.2025231108»
def site := TaxLaw.StatutoryCases.«CA:24471.5@RTC24471.5.2025231108»
theorem version : site.anchor = { key := "CA:24471.5@RTC24471.5.2025231108", digest := "3d8955038ba823f8101be862e6887f01744d55eddf98ea96dc82714dbb89f7cd" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.corporation, reference := { number := "381", labels := ["c", "20"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "381", labels := ["c", "20"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:24471.5@RTC24471.5.2025231108»
theorem «CA:24471.5@RTC24471.5.2025231108» : Checked TaxLaw.StatutoryCases.«CA:24471.5@RTC24471.5.2025231108» Registered.positions2761 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:24471.5@RTC24471.5.2025231108».rule.agrees⟩

namespace «CA:24661.6@RTC24661.6.2025231112»
def site := TaxLaw.StatutoryCases.«CA:24661.6@RTC24661.6.2025231112»
theorem version : site.anchor = { key := "CA:24661.6@RTC24661.6.2025231112", digest := "1de07bf1d2701beeee79fd386cd22fee3728f0044f84444ec8a2e190d11e00a1" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.corporation, reference := { number := "451", labels := ["k"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "451", labels := ["k"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:24661.6@RTC24661.6.2025231112»
theorem «CA:24661.6@RTC24661.6.2025231112» : Checked TaxLaw.StatutoryCases.«CA:24661.6@RTC24661.6.2025231112» Registered.positions2785 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:24661.6@RTC24661.6.2025231112».rule.agrees⟩

namespace «CA:24691@RTC24691.19881178»
def site := TaxLaw.StatutoryCases.«CA:24691@RTC24691.19881178»
theorem version : site.anchor = { key := "CA:24691@RTC24691.19881178", digest := "872d7724beae118116459322243eaf31935f75a507c9b88ff468668e0509cbea" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.corporation, reference := { number := "465", labels := [] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.incorporatedWithStateModifications { number := "465", labels := [] } { year := 2025, month := 1, day := 1 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:24691@RTC24691.19881178»
theorem «CA:24691@RTC24691.19881178» : Checked TaxLaw.StatutoryCases.«CA:24691@RTC24691.19881178» Registered.positions2807 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:24691@RTC24691.19881178».rule.agrees⟩

namespace «CA:24873@RTC24873.199269826»
def site := TaxLaw.StatutoryCases.«CA:24873@RTC24873.199269826»
theorem version : site.anchor = { key := "CA:24873@RTC24873.199269826", digest := "e31bf454823cf2f9ad6d8f105bb093d8018bd203fcf5bdb79ff0c757a00c3b30" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.corporation, reference := { number := "860F", labels := ["a"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "860F", labels := ["a"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:24873@RTC24873.199269826»
theorem «CA:24873@RTC24873.199269826» : Checked TaxLaw.StatutoryCases.«CA:24873@RTC24873.199269826» Registered.positions2824 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:24873@RTC24873.199269826».rule.agrees⟩

namespace «CA:24954.1@RTC24954.1.1998322101»
def site := TaxLaw.StatutoryCases.«CA:24954.1@RTC24954.1.1998322101»
theorem version : site.anchor = { key := "CA:24954.1@RTC24954.1.1998322101", digest := "e0afd79424ea6b294ca202a6fc32b1741599f2640229dd55d7284cb36c33d362" } := rfl
def input : site.rule.Facts := { regime := TaxLaw.CheckEffective.Part.corporation, reference := { number := "1042", labels := ["g"] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConformity.Instruction.barred { number := "1042", labels := ["g"] })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:24954.1@RTC24954.1.1998322101»
theorem «CA:24954.1@RTC24954.1.1998322101» : Checked TaxLaw.StatutoryCases.«CA:24954.1@RTC24954.1.1998322101» Registered.positions2861 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:24954.1@RTC24954.1.1998322101».rule.agrees⟩

namespace «CA:25139@RTC25139.19662»
def site := TaxLaw.StatutoryCases.«CA:25139@RTC25139.19662»
theorem version : site.anchor = { key := "CA:25139@RTC25139.19662", digest := "167f7e299be6b91de3db4097488f84aae513cacdc17655609c95c53d1e832249" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.permissionToCite
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC §§25120–25139", designation := "Uniform Division of Income for Tax Purposes Act" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:25139@RTC25139.19662»
theorem «CA:25139@RTC25139.19662» : Checked TaxLaw.StatutoryCases.«CA:25139@RTC25139.19662» Registered.positions2943 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:25139@RTC25139.19662».rule.agrees⟩

namespace «CA:2605@RTC2605.19975464»
def site := TaxLaw.StatutoryCases.«CA:2605@RTC2605.19975464»
theorem version : site.anchor = { key := "CA:2605@RTC2605.19975464", digest := "6c59faa8e0bb772083c3e67562bd7a7ca4625832593f6a05f94f885f9b5385cc" } := rfl
def input : site.rule.Facts := { roll := { fiscalYear := TaxLaw.CheckCalifornia.SecuredYear.starting2025, county := 1, resolution := none }, kind := TaxLaw.CheckCalifornia.PropertyClass.realEstate, securedRoll := true, lienOnLand := true, collectedWithCountyTaxOrSecuredRollTaxOrAssessment := true, annualCents := 10001, rollPutsOddCentInSecondInstallment := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { dueNovemberFirst := { year := 2025, month := 11, day := 1 }, firstCents := 5001, dueFebruaryFirst := some { year := 2026, month := 2, day := 1 }, secondCents := 5000 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:2605@RTC2605.19975464»
theorem «CA:2605@RTC2605.19975464» : Checked TaxLaw.StatutoryCases.«CA:2605@RTC2605.19975464» Registered.positions2988 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:2605@RTC2605.19975464».rule.agrees⟩

namespace «CA:2606@RTC2606.19975465»
def site := TaxLaw.StatutoryCases.«CA:2606@RTC2606.19975465»
theorem version : site.anchor = { key := "CA:2606@RTC2606.19975465", digest := "0331987408b4277bee89e594b889524ae57b7957bfe441462a4806dd49aba898" } := rfl
def input : site.rule.Facts := { roll := { fiscalYear := TaxLaw.CheckCalifornia.SecuredYear.starting2025, county := 1, resolution := none }, kind := TaxLaw.CheckCalifornia.PropertyClass.realEstate, securedRoll := true, lienOnLand := true, collectedWithCountyTaxOrSecuredRollTaxOrAssessment := true, annualCents := 10001, rollPutsOddCentInSecondInstallment := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { dueNovemberFirst := { year := 2025, month := 11, day := 1 }, firstCents := 5001, dueFebruaryFirst := some { year := 2026, month := 2, day := 1 }, secondCents := 5000 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:2606@RTC2606.19975465»
theorem «CA:2606@RTC2606.19975465» : Checked TaxLaw.StatutoryCases.«CA:2606@RTC2606.19975465» Registered.positions2989 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:2606@RTC2606.19975465».rule.agrees⟩

namespace «CA:2610.5@RTC2610.5.199994123»
def site := TaxLaw.StatutoryCases.«CA:2610.5@RTC2610.5.199994123»
theorem version : site.anchor = { key := "CA:2610.5@RTC2610.5.199994123", digest := "56c2f6d206de7a194c73e9f585135e7cc6a76186140d404ce24197f89a956580" } := rfl
def input : site.rule.Facts := { roll := { fiscalYear := TaxLaw.CheckCalifornia.SecuredYear.starting2025, county := 1, resolution := none }, securedRoll := true, taxDueCents := 10000, mailedToAddressOnRoll := true, sentToEmailSuppliedAndAuthorizedByTaxpayer := false, assesseeOrFeeOwnerDemonstratedFailureToSendCausedDelinquency := false, billDay := some 334, fullPrincipalPaidDay := some 364, proceduresRecommendedByCollector := true, supervisorsAuthorizedProcedures := true, collectorEstablishedProcedures := true, proceduresIncludeNewOwnerProvision := true, acquiredAfterLienDate := false, provedFailureToNotifyNewOwnerCausedDelinquency := false, june30OfFiscalYearNamedAsAssessee := 546, collectorRecommendsCancellation := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mailOrTransmitBillOrCopyBy := some { year := 2025, month := 11, day := 1 }, nonreceiptAloneReleasesLienOrBarsPenalty := false, penaltyFreePeriodAtLeastDays := 30, mustCancelPenalty := true, mayConsiderCancellationUnderCountyProcedures := true, supervisorsMayCancelByResolutionForNewOwner := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:2610.5@RTC2610.5.199994123»
theorem «CA:2610.5@RTC2610.5.199994123» : Checked TaxLaw.StatutoryCases.«CA:2610.5@RTC2610.5.199994123» Registered.positions2995 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:2610.5@RTC2610.5.199994123».rule.agrees⟩

namespace «CA:2617@RTC2617.19915329»
def site := TaxLaw.StatutoryCases.«CA:2617@RTC2617.19915329»
theorem version : site.anchor = { key := "CA:2617@RTC2617.19915329", digest := "985b888204244ffa1033eab19b06e3c37cb96a9aa793d4ddcdf08946c15289d4" } := rfl
def input : site.rule.Facts := { calendar := { roll := { fiscalYear := TaxLaw.CheckCalifornia.SecuredYear.starting2025, county := 1, resolution := none }, secondInstallment := false, consecutiveDaysStartingAtNominalDeadline := [{ legalHoliday := false, ordinaryClosingSecond := 61200, closureBySupervisorsAtSecond := none }] }, onSecuredRoll := true, kind := TaxLaw.CheckCalifornia.PropertyClass.realEstate, installmentDueCents := 50000, posted := [({ day := 344, secondOfDay := 61200 }, 20000), ({ day := 344, secondOfDay := 61201 }, 30000)], governingBillSentOn := some 299, collectorFailedToSendToEitherAuthorizedAddress := false, assesseeOrOwnerDemonstratedThatFailureCausedDelinquency := false, fire := { propertyZIP := 91367, taxesPaidThroughImpoundAccount := false, thisTaxDelinquentOnJanuary6 := false, plan := TaxLaw.CheckCalifornia.FirePaymentPlan.none, requiredPlanPaymentsAllMadeByJanuary7 := false } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { statutoryCutoff := { day := 344, secondOfDay := 61200 }, principalUnpaidAtCutoffCents := 30000, attachedPenaltyTenthsOfCent := 0, fireSuspensionThrough := some { year := 2026, month := 4, day := 10 } }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:2617@RTC2617.19915329»
theorem «CA:2617@RTC2617.19915329» : Checked TaxLaw.StatutoryCases.«CA:2617@RTC2617.19915329» Registered.positions3016 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:2617@RTC2617.19915329».rule.agrees⟩

namespace «CA:2618@RTC2618.199153210»
def site := TaxLaw.StatutoryCases.«CA:2618@RTC2618.199153210»
theorem version : site.anchor = { key := "CA:2618@RTC2618.199153210", digest := "c864da8454a321d8e85444b2fc3c929380579e95bd9920e7886ba319291e85b3" } := rfl
def input : site.rule.Facts := { calendar := { roll := { fiscalYear := TaxLaw.CheckCalifornia.SecuredYear.ending2025, county := 1, resolution := none }, secondInstallment := true, consecutiveDaysStartingAtNominalDeadline := [{ legalHoliday := false, ordinaryClosingSecond := 61200, closureBySupervisorsAtSecond := none }] }, onSecuredRoll := true, kind := TaxLaw.CheckCalifornia.PropertyClass.realEstate, installmentDueCents := 50000, posted := [({ day := 100, secondOfDay := 61200 }, 20000), ({ day := 100, secondOfDay := 61201 }, 30000)], governingBillSentOn := some 55, collectorFailedToSendToEitherAuthorizedAddress := false, assesseeOrOwnerDemonstratedThatFailureCausedDelinquency := false, fire := { propertyZIP := 91367, taxesPaidThroughImpoundAccount := false, thisTaxDelinquentOnJanuary6 := false, plan := TaxLaw.CheckCalifornia.FirePaymentPlan.none, requiredPlanPaymentsAllMadeByJanuary7 := false } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { statutoryCutoff := { day := 100, secondOfDay := 61200 }, principalUnpaidAtCutoffCents := 30000, attachedPenaltyTenthsOfCent := 0, fireSuspensionThrough := some { year := 2026, month := 4, day := 10 } }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:2618@RTC2618.199153210»
theorem «CA:2618@RTC2618.199153210» : Checked TaxLaw.StatutoryCases.«CA:2618@RTC2618.199153210» Registered.positions3017 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:2618@RTC2618.199153210».rule.agrees⟩

namespace «CA:2619@RTC2619.199470520»
def site := TaxLaw.StatutoryCases.«CA:2619@RTC2619.199470520»
theorem version : site.anchor = { key := "CA:2619@RTC2619.199470520", digest := "c01b75bbd54919ba29768853b1093b6a4fb6b5851cac08edf9cd522cafd45cb3" } := rfl
def input : site.rule.Facts := { roll := { fiscalYear := TaxLaw.CheckCalifornia.SecuredYear.starting2025, county := 1, resolution := none }, secondInstallment := false, consecutiveDaysStartingAtNominalDeadline := [{ legalHoliday := true, ordinaryClosingSecond := 61200, closureBySupervisorsAtSecond := none }, { legalHoliday := false, ordinaryClosingSecond := 61200, closureBySupervisorsAtSecond := some 57600 }, { legalHoliday := false, ordinaryClosingSecond := 64800, closureBySupervisorsAtSecond := none }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special { day := 346, secondOfDay := 64800 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:2619@RTC2619.199470520»
theorem «CA:2619@RTC2619.199470520» : Checked TaxLaw.StatutoryCases.«CA:2619@RTC2619.199470520» Registered.positions3018 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:2619@RTC2619.199470520».rule.agrees⟩

namespace «CA:2700.1@RTC2700.1.19611926»
def site := TaxLaw.StatutoryCases.«CA:2700.1@RTC2700.1.19611926»
theorem version : site.anchor = { key := "CA:2700.1@RTC2700.1.19611926", digest := "ea1238a6ffe1b7cf36592599eefcc47c248a6c1d0b12197306063aa4b13c8df9" } := rfl
def input : site.rule.Facts := { roll := { fiscalYear := TaxLaw.CheckCalifornia.SecuredYear.starting2025, county := 1, resolution := some { county := 1, effectiveAssessmentYear := 2024, adoptedInstant := 15, requiredInstallmentEntryInstantForEffectiveYear := 16, firstYearDiscontinued := none } }, kind := TaxLaw.CheckCalifornia.PropertyClass.realEstate, securedRoll := true, lienOnLand := true, collectedWithCountyTaxOrSecuredRollTaxOrAssessment := true, annualCents := 10001, rollPutsOddCentInSecondInstallment := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { dueNovemberFirst := { year := 2025, month := 11, day := 1 }, firstCents := 5001, dueFebruaryFirst := some { year := 2026, month := 2, day := 1 }, secondCents := 5000 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:2700.1@RTC2700.1.19611926»
theorem «CA:2700.1@RTC2700.1.19611926» : Checked TaxLaw.StatutoryCases.«CA:2700.1@RTC2700.1.19611926» Registered.positions3036 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:2700.1@RTC2700.1.19611926».rule.agrees⟩

namespace «CA:2700@RTC2700.2006538611»
def site := TaxLaw.StatutoryCases.«CA:2700@RTC2700.2006538611»
theorem version : site.anchor = { key := "CA:2700@RTC2700.2006538611", digest := "a080e9d29b6d744c92650971314b5f0254bdf30b73cf00e5c3cd16fc9e849c43" } := rfl
def input : site.rule.Facts := { fiscalYear := TaxLaw.CheckCalifornia.SecuredYear.starting2025, county := 1, resolution := some { county := 1, effectiveAssessmentYear := 2024, adoptedInstant := 15, requiredInstallmentEntryInstantForEffectiveYear := 16, firstYearDiscontinued := none } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.SecuredChapter.alternativeInThisCounty [2605, 2606, 2607, 2617, 2618, 2621, 2624])
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:2700@RTC2700.2006538611»
theorem «CA:2700@RTC2700.2006538611» : Checked TaxLaw.StatutoryCases.«CA:2700@RTC2700.2006538611» Registered.positions3037 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:2700@RTC2700.2006538611».rule.agrees⟩

namespace «CA:2701@RTC2701.1949246»
def site := TaxLaw.StatutoryCases.«CA:2701@RTC2701.1949246»
theorem version : site.anchor = { key := "CA:2701@RTC2701.1949246", digest := "09c902e62740de9c3b1b5c8b7b7f53d57611972cc04a166905a37f2b4a217bdd" } := rfl
def input : site.rule.Facts := { roll := { fiscalYear := TaxLaw.CheckCalifornia.SecuredYear.starting2025, county := 1, resolution := some { county := 1, effectiveAssessmentYear := 2024, adoptedInstant := 15, requiredInstallmentEntryInstantForEffectiveYear := 16, firstYearDiscontinued := none } }, kind := TaxLaw.CheckCalifornia.PropertyClass.realEstate, securedRoll := true, lienOnLand := true, collectedWithCountyTaxOrSecuredRollTaxOrAssessment := true, annualCents := 10001, rollPutsOddCentInSecondInstallment := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { dueNovemberFirst := { year := 2025, month := 11, day := 1 }, firstCents := 5001, dueFebruaryFirst := some { year := 2026, month := 2, day := 1 }, secondCents := 5000 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:2701@RTC2701.1949246»
theorem «CA:2701@RTC2701.1949246» : Checked TaxLaw.StatutoryCases.«CA:2701@RTC2701.1949246» Registered.positions3038 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:2701@RTC2701.1949246».rule.agrees⟩

namespace «CA:2702@RTC2702.1955384»
def site := TaxLaw.StatutoryCases.«CA:2702@RTC2702.1955384»
theorem version : site.anchor = { key := "CA:2702@RTC2702.1955384", digest := "4d423b0a3590eb7a3e7a5e82d4ecd0a663406ebb738fd5ca1370af003f80140b" } := rfl
def input : site.rule.Facts := { roll := { fiscalYear := TaxLaw.CheckCalifornia.SecuredYear.starting2025, county := 1, resolution := some { county := 1, effectiveAssessmentYear := 2024, adoptedInstant := 15, requiredInstallmentEntryInstantForEffectiveYear := 16, firstYearDiscontinued := none } }, kind := TaxLaw.CheckCalifornia.PropertyClass.realEstate, securedRoll := true, lienOnLand := true, collectedWithCountyTaxOrSecuredRollTaxOrAssessment := true, annualCents := 10001, rollPutsOddCentInSecondInstallment := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { dueNovemberFirst := { year := 2025, month := 11, day := 1 }, firstCents := 5001, dueFebruaryFirst := some { year := 2026, month := 2, day := 1 }, secondCents := 5000 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:2702@RTC2702.1955384»
theorem «CA:2702@RTC2702.1955384» : Checked TaxLaw.StatutoryCases.«CA:2702@RTC2702.1955384» Registered.positions3039 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:2702@RTC2702.1955384».rule.agrees⟩

namespace «CA:2704@RTC2704.199153212»
def site := TaxLaw.StatutoryCases.«CA:2704@RTC2704.199153212»
theorem version : site.anchor = { key := "CA:2704@RTC2704.199153212", digest := "82f46be4017f1641e7360c01ee5f3b7d960a597537d2b7d053c4aa688812bae2" } := rfl
def input : site.rule.Facts := { calendar := { roll := { fiscalYear := TaxLaw.CheckCalifornia.SecuredYear.starting2025, county := 1, resolution := some { county := 1, effectiveAssessmentYear := 2024, adoptedInstant := 15, requiredInstallmentEntryInstantForEffectiveYear := 16, firstYearDiscontinued := none } }, secondInstallment := false, consecutiveDaysStartingAtNominalDeadline := [{ legalHoliday := false, ordinaryClosingSecond := 61200, closureBySupervisorsAtSecond := none }] }, onSecuredRoll := true, kind := TaxLaw.CheckCalifornia.PropertyClass.realEstate, installmentDueCents := 50000, posted := [({ day := 344, secondOfDay := 61200 }, 20000), ({ day := 344, secondOfDay := 61201 }, 30000)], governingBillSentOn := some 299, collectorFailedToSendToEitherAuthorizedAddress := false, assesseeOrOwnerDemonstratedThatFailureCausedDelinquency := false, fire := { propertyZIP := 91367, taxesPaidThroughImpoundAccount := false, thisTaxDelinquentOnJanuary6 := false, plan := TaxLaw.CheckCalifornia.FirePaymentPlan.none, requiredPlanPaymentsAllMadeByJanuary7 := false } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { statutoryCutoff := { day := 344, secondOfDay := 61200 }, principalUnpaidAtCutoffCents := 30000, attachedPenaltyTenthsOfCent := 0, fireSuspensionThrough := some { year := 2026, month := 4, day := 10 } }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:2704@RTC2704.199153212»
theorem «CA:2704@RTC2704.199153212» : Checked TaxLaw.StatutoryCases.«CA:2704@RTC2704.199153212» Registered.positions3041 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:2704@RTC2704.199153212».rule.agrees⟩

namespace «CA:2705.5@RTC2705.5.199470521»
def site := TaxLaw.StatutoryCases.«CA:2705.5@RTC2705.5.199470521»
theorem version : site.anchor = { key := "CA:2705.5@RTC2705.5.199470521", digest := "a173ee8fef076c9f23928055f81b3426deeddce416a250967990eaefa31c4666" } := rfl
def input : site.rule.Facts := { roll := { fiscalYear := TaxLaw.CheckCalifornia.SecuredYear.starting2025, county := 1, resolution := some { county := 1, effectiveAssessmentYear := 2024, adoptedInstant := 15, requiredInstallmentEntryInstantForEffectiveYear := 16, firstYearDiscontinued := none } }, secondInstallment := false, consecutiveDaysStartingAtNominalDeadline := [{ legalHoliday := true, ordinaryClosingSecond := 61200, closureBySupervisorsAtSecond := none }, { legalHoliday := false, ordinaryClosingSecond := 61200, closureBySupervisorsAtSecond := some 57600 }, { legalHoliday := false, ordinaryClosingSecond := 64800, closureBySupervisorsAtSecond := none }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special { day := 346, secondOfDay := 64800 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:2705.5@RTC2705.5.199470521»
theorem «CA:2705.5@RTC2705.5.199470521» : Checked TaxLaw.StatutoryCases.«CA:2705.5@RTC2705.5.199470521» Registered.positions3042 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:2705.5@RTC2705.5.199470521».rule.agrees⟩

namespace «CA:2705@RTC2705.199153213»
def site := TaxLaw.StatutoryCases.«CA:2705@RTC2705.199153213»
theorem version : site.anchor = { key := "CA:2705@RTC2705.199153213", digest := "d5f46d8c14d62440def5661faa3d98b5a6d73100af275b99ee6cb8a85bfd4b45" } := rfl
def input : site.rule.Facts := { calendar := { roll := { fiscalYear := TaxLaw.CheckCalifornia.SecuredYear.ending2025, county := 1, resolution := some { county := 1, effectiveAssessmentYear := 2024, adoptedInstant := 15, requiredInstallmentEntryInstantForEffectiveYear := 16, firstYearDiscontinued := none } }, secondInstallment := true, consecutiveDaysStartingAtNominalDeadline := [{ legalHoliday := false, ordinaryClosingSecond := 61200, closureBySupervisorsAtSecond := none }] }, onSecuredRoll := true, kind := TaxLaw.CheckCalifornia.PropertyClass.realEstate, installmentDueCents := 50000, posted := [({ day := 100, secondOfDay := 61200 }, 20000), ({ day := 100, secondOfDay := 61201 }, 30000)], governingBillSentOn := some 55, collectorFailedToSendToEitherAuthorizedAddress := false, assesseeOrOwnerDemonstratedThatFailureCausedDelinquency := false, fire := { propertyZIP := 91367, taxesPaidThroughImpoundAccount := false, thisTaxDelinquentOnJanuary6 := false, plan := TaxLaw.CheckCalifornia.FirePaymentPlan.none, requiredPlanPaymentsAllMadeByJanuary7 := false } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { statutoryCutoff := { day := 100, secondOfDay := 61200 }, principalUnpaidAtCutoffCents := 30000, attachedPenaltyTenthsOfCent := 0, fireSuspensionThrough := some { year := 2026, month := 4, day := 10 } }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:2705@RTC2705.199153213»
theorem «CA:2705@RTC2705.199153213» : Checked TaxLaw.StatutoryCases.«CA:2705@RTC2705.199153213» Registered.positions3043 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:2705@RTC2705.199153213».rule.agrees⟩

namespace «CA:30001@RTC30001.19896341»
def site := TaxLaw.StatutoryCases.«CA:30001@RTC30001.19896341»
theorem version : site.anchor = { key := "CA:30001@RTC30001.19896341", digest := "7b9e0683ae53870619a637bc8e0346779d121ca390915c61d69d0eb1340b55fc" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 13", designation := "Cigarette and Tobacco Products Tax Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30001@RTC30001.19896341»
theorem «CA:30001@RTC30001.19896341» : Checked TaxLaw.StatutoryCases.«CA:30001@RTC30001.19896341» Registered.positions3141 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30001@RTC30001.19896341».rule.agrees⟩

namespace «CA:30191@RTC30191.200092316»
def site := TaxLaw.StatutoryCases.«CA:30191@RTC30191.200092316»
theorem version : site.anchor = { key := "CA:30191@RTC30191.200092316", digest := "04595ae9d47bc42bc1564d0b086b6767bb9b907b5c24291f3a47676c508e9386" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, penaltySection := "30190", penaltySubdivision := "e", reliefSought := true, filedFactualStatementUnderPenaltyOfPerjury := true, agencyFoundReasonableCause := true, agencyFoundCircumstancesBeyondControl := true, agencyFoundOrdinaryCare := true, agencyFoundAbsenceOfWillfulNeglect := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustRelieveOnAgencyFindings := true, swornFactualStatementStillDueUnderThisSection := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30191@RTC30191.200092316»
theorem «CA:30191@RTC30191.200092316» : Checked TaxLaw.StatutoryCases.«CA:30191@RTC30191.200092316» Registered.positions3261 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30191@RTC30191.200092316».rule.agrees⟩

namespace «CA:30204@RTC30204.19591040»
def site := TaxLaw.StatutoryCases.«CA:30204@RTC30204.19591040»
theorem version : site.anchor = { key := "CA:30204@RTC30204.19591040", digest := "04c35a8550425c88a836b057734f66a1e2a817ec6511de58535219384788648d" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, determinationOrAssessmentMade := true, commissionerProposalSection := none, deficiencyComponentsCents := [(1, { negligentOrNeglectful := true, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }), (9999, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false })], firstSalesAudit := false, evidenceExcludesGoodFaithReasonableReportingBelief := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { hundredthsOfCent := 100000, expresslyCumulative := false, regulation1703GenerallyOmitOnFirstAudit := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30204@RTC30204.19591040»
theorem «CA:30204@RTC30204.19591040» : Checked TaxLaw.StatutoryCases.«CA:30204@RTC30204.19591040» Registered.positions3267 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30204@RTC30204.19591040».rule.agrees⟩

namespace «CA:30205@RTC30205.19591040»
def site := TaxLaw.StatutoryCases.«CA:30205@RTC30205.19591040»
theorem version : site.anchor = { key := "CA:30205@RTC30205.19591040", digest := "78a88f9f10d259d1fca0121a466ba88af0b6aa889c094a92b7e5ac67d27df8ab" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, determinationOrAssessmentMade := true, commissionerProposalSection := none, deficiencyComponentsCents := [(1, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := true, intentToDefraud := true, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }), (9999, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false })], firstSalesAudit := false, evidenceExcludesGoodFaithReasonableReportingBelief := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { hundredthsOfCent := 250000, expresslyCumulative := false, regulation1703GenerallyOmitOnFirstAudit := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30205@RTC30205.19591040»
theorem «CA:30205@RTC30205.19591040» : Checked TaxLaw.StatutoryCases.«CA:30205@RTC30205.19591040» Registered.positions3268 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30205@RTC30205.19591040».rule.agrees⟩

namespace «CA:30206@RTC30206.202449934»
def site := TaxLaw.StatutoryCases.«CA:30206@RTC30206.202449934»
theorem version : site.anchor = { key := "CA:30206@RTC30206.202449934", digest := "2f0fd0aaf8f8a36eb5abfddb641f868857058737bc50622cad6f51d175e6a2d7" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.deficiency, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [TaxLaw.CheckCalifornia.ServiceComponent.determination], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30206@RTC30206.202449934»
theorem «CA:30206@RTC30206.202449934» : Checked TaxLaw.StatutoryCases.«CA:30206@RTC30206.202449934» Registered.positions3269 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30206@RTC30206.202449934».rule.agrees⟩

namespace «CA:30224@RTC30224.19591040»
def site := TaxLaw.StatutoryCases.«CA:30224@RTC30224.19591040»
theorem version : site.anchor = { key := "CA:30224@RTC30224.19591040", digest := "0fe8f47001dbafe6b133d84885717a0c24ab9da1ca554c31e476334f7d4bae8d" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, party := TaxLaw.CheckCalifornia.OmissionParty.other, requiredReturnOrReport := TaxLaw.CheckCalifornia.FilingStatus.neglectedOrRefused, cause := { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := true, intentToDefraud := true, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }, assessedTaxOrFeeCents := 10001, otherNonPenaltyAmountRequiredCents := 0 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { additionalHundredthsOfCent := 250025, cumulativeWithBasePenaltyUnderRTC := 30221 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30224@RTC30224.19591040»
theorem «CA:30224@RTC30224.19591040» : Checked TaxLaw.StatutoryCases.«CA:30224@RTC30224.19591040» Registered.positions3282 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30224@RTC30224.19591040».rule.agrees⟩

namespace «CA:30225@RTC30225.202449938»
def site := TaxLaw.StatutoryCases.«CA:30225@RTC30225.202449938»
theorem version : site.anchor = { key := "CA:30225@RTC30225.202449938", digest := "5237fd4a1a5695e3b5a35d2fe3c14c78acd799d2e620b483b4e76e80ac149f15" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.nonfilingEstimate, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [TaxLaw.CheckCalifornia.ServiceComponent.estimate, TaxLaw.CheckCalifornia.ServiceComponent.determination, TaxLaw.CheckCalifornia.ServiceComponent.penalty], servePromptlyAfterDetermination := true, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30225@RTC30225.202449938»
theorem «CA:30225@RTC30225.202449938» : Checked TaxLaw.StatutoryCases.«CA:30225@RTC30225.202449938» Registered.positions3283 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30225@RTC30225.202449938».rule.agrees⟩

namespace «CA:30244@RTC30244.202449940»
def site := TaxLaw.StatutoryCases.«CA:30244@RTC30244.202449940»
theorem version : site.anchor = { key := "CA:30244@RTC30244.202449940", digest := "e82dece72612b52b1ccab1e5c01c89500fc30081fc4c0f19db0dc6d2aadb6fe5" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.jeopardyArticle, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := false, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30244@RTC30244.202449940»
theorem «CA:30244@RTC30244.202449940» : Checked TaxLaw.StatutoryCases.«CA:30244@RTC30244.202449940» Registered.positions3288 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30244@RTC30244.202449940».rule.agrees⟩

namespace «CA:30261.5@RTC30261.5.1967881»
def site := TaxLaw.StatutoryCases.«CA:30261.5@RTC30261.5.1967881»
theorem version : site.anchor = { key := "CA:30261.5@RTC30261.5.1967881", digest := "1eaf5aef73b7cf86e61a5274b0c6cc731377cc5691aa5d70e980fc05ee00bbd5" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, kind := TaxLaw.CheckCalifornia.RequestKind.redetermination, written := true, specificGrounds := true, daysUntilOrderOrDecision := some 1 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { writingAndSpecificGroundsPresent := true, mayAmendToAddGrounds := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30261.5@RTC30261.5.1967881»
theorem «CA:30261.5@RTC30261.5.1967881» : Checked TaxLaw.StatutoryCases.«CA:30261.5@RTC30261.5.1967881» Registered.positions3289 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30261.5@RTC30261.5.1967881».rule.agrees⟩

namespace «CA:30261@RTC30261.1982454169»
def site := TaxLaw.StatutoryCases.«CA:30261@RTC30261.1982454169»
theorem version : site.anchor = { key := "CA:30261@RTC30261.1982454169", digest := "8ec76557ded2d8479c3b2628107c0590a3b01dfd9fb58dd55f2b5a529b43e8a3" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.other, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.PetitionDisposition.rightToPetition 132 false false)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30261@RTC30261.1982454169»
theorem «CA:30261@RTC30261.1982454169» : Checked TaxLaw.StatutoryCases.«CA:30261@RTC30261.1982454169» Registered.positions3290 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30261@RTC30261.1982454169».rule.agrees⟩

namespace «CA:30262@RTC30262.19591040»
def site := TaxLaw.StatutoryCases.«CA:30262@RTC30262.19591040»
theorem version : site.anchor = { key := "CA:30262@RTC30262.19591040", digest := "5b1624c33b55d898bd452dd2485fd76d5c074aec6b7191c057eb1dc97aaa648a" } := rfl
def input : site.rule.Facts := { request := { account := TaxLaw.CheckCalifornia.Account.cigarettes, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.other, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }, noticeIssuedDay := 100, filedDay := 132, oralHearingRequestedInPetition := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustReconsider := true, grantOralHearingWithTimeAndPlaceNoticeDays := some 10, evidenceAndArgumentBeforeBoardOrRepresentative := false, notifyCommissionerToo := false, expresslyWritten := false, noticeMethodUnderRTC := none, mayContinueIfNecessary := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30262@RTC30262.19591040»
theorem «CA:30262@RTC30262.19591040» : Checked TaxLaw.StatutoryCases.«CA:30262@RTC30262.19591040» Registered.positions3291 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30262@RTC30262.19591040».rule.agrees⟩

namespace «CA:30263@RTC30263.202449941»
def site := TaxLaw.StatutoryCases.«CA:30263@RTC30263.202449941»
theorem version : site.anchor = { key := "CA:30263@RTC30263.202449941", digest := "2206f39bb36eaf9374197654bdc5291426bd7d450b886b97c19f80735be8582f" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, orderOrDecisionOnRedetermination := true, insuranceDeficiencyAssessment := false, addressedToPetitioner := true, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, notice := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 100 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { statutoryFinalityDay := 130, thisSectionMakesResultingAssessmentPayableThen := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30263@RTC30263.202449941»
theorem «CA:30263@RTC30263.202449941» : Checked TaxLaw.StatutoryCases.«CA:30263@RTC30263.202449941» Registered.positions3292 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30263@RTC30263.202449941».rule.agrees⟩

namespace «CA:30264@RTC30264.19591040»
def site := TaxLaw.StatutoryCases.«CA:30264@RTC30264.19591040»
theorem version : site.anchor = { key := "CA:30264@RTC30264.19591040", digest := "b51e7e3e0efa5f0db0b438d29877558873667cdada90587ee98aed4a3648ca5b" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, finalDay := 130, consecutiveHolidaysStartingOnFinalDay := 2, principalCents := 50000, paidOrCreditedToPrincipal := [(132, 20000), (133, 30000)], asOfEndOfDay := 140 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { determinationDueInFullOnFinalityDay := 130, lastTimelyPaymentDay := 132, addedPenaltyTenthsOfCent := 30000, remittanceAndCopy := TaxLaw.CheckCalifornia.NoticeRemittance.noAdditionalDirectionHere }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30264@RTC30264.19591040»
theorem «CA:30264@RTC30264.19591040» : Checked TaxLaw.StatutoryCases.«CA:30264@RTC30264.19591040» Registered.positions3293 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30264@RTC30264.19591040».rule.agrees⟩

namespace «CA:30265@RTC30265.202449942»
def site := TaxLaw.StatutoryCases.«CA:30265@RTC30265.202449942»
theorem version : site.anchor = { key := "CA:30265@RTC30265.202449942", digest := "d879cc755e8674174a0e2d522351c7536d59a0ecdd782167229b99c5a2e29f0a" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.redeterminationArticle, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30265@RTC30265.202449942»
theorem «CA:30265@RTC30265.202449942» : Checked TaxLaw.StatutoryCases.«CA:30265@RTC30265.202449942» Registered.positions3294 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30265@RTC30265.202449942».rule.agrees⟩

namespace «CA:30302@RTC30302.19741516»
def site := TaxLaw.StatutoryCases.«CA:30302@RTC30302.19741516»
theorem version : site.anchor = { key := "CA:30302@RTC30302.19741516", digest := "91b00b19f0657fcebc4a1299355d722f55c99163bcd08f8c1b80217f52ee2fae" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.collectDelinquency, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.mayAttachUnderCCPTitle6point5Chapter5Without485010Showing)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30302@RTC30302.19741516»
theorem «CA:30302@RTC30302.19741516» : Checked TaxLaw.StatutoryCases.«CA:30302@RTC30302.19741516» Registered.positions3304 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30302@RTC30302.19741516».rule.agrees⟩

namespace «CA:30353@RTC30353.199610037»
def site := TaxLaw.StatutoryCases.«CA:30353@RTC30353.199610037»
theorem version : site.anchor = { key := "CA:30353@RTC30353.199610037", digest := "76a88caa09de7adc31925ad6ff74b0804bedaf16534b1fa55b90aded5c2faa15" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, debtorIsPartnership := true, writtenAgreement := true, titleToAllBusinessAssetsInPartnershipNameRequired := true, applicantFurnishedToAgencyAt := TaxLaw.CheckCalifornia.FurnishedAt.sellerPermitApplication }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.FirmProtection.preserveCorporations16307cAndD)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30353@RTC30353.199610037»
theorem «CA:30353@RTC30353.199610037» : Checked TaxLaw.StatutoryCases.«CA:30353@RTC30353.199610037» Registered.positions3319 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30353@RTC30353.199610037».rule.agrees⟩

namespace «CA:30363@RTC30363.19591040»
def site := TaxLaw.StatutoryCases.«CA:30363@RTC30363.19591040»
theorem version : site.anchor = { key := "CA:30363@RTC30363.19591040", digest := "e62061925306c752c3482d34c55d1bc44c6788fdb083e7938e08368bc1f56657" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, kind := TaxLaw.CheckCalifornia.RequestKind.taxRefund, inWriting := true, identifiesSpecificGrounds := true, signature := TaxLaw.CheckCalifornia.Signature.claimant, classMembers := [] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ClaimForm.meetsThisSectionsForm)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30363@RTC30363.19591040»
theorem «CA:30363@RTC30363.19591040» : Checked TaxLaw.StatutoryCases.«CA:30363@RTC30363.19591040» Registered.positions3333 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30363@RTC30363.19591040».rule.agrees⟩

namespace «CA:30367@RTC30367.19984206»
def site := TaxLaw.StatutoryCases.«CA:30367@RTC30367.19984206»
theorem version : site.anchor = { key := "CA:30367@RTC30367.19984206", digest := "8064cb2f6d282a3928a701d414ed4a4e379fd2aa464ff76f5fab206fd6202cbb" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, overpaidCents := 2100, insurerOrSurplusLineBroker := true, agencyFoundIntentional := false, agencyFoundCareless := false, agencyFoundOutsideBonaFideOrderlyDischargeOfReasonablySupposedLiability := false, filedRefundClaim := true, claimantRequestedDeferral := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { allInterestOnOverpaymentForbidden := false, mayConditionDeferralOnWaiverLimitedToRequestedPeriod := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30367@RTC30367.19984206»
theorem «CA:30367@RTC30367.19984206» : Checked TaxLaw.StatutoryCases.«CA:30367@RTC30367.19984206» Registered.positions3337 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30367@RTC30367.19984206».rule.agrees⟩

namespace «CA:30382@RTC30382.199860925»
def site := TaxLaw.StatutoryCases.«CA:30382@RTC30382.199860925»
theorem version : site.anchor = { key := "CA:30382@RTC30382.199860925", digest := "99cd42756fa24866db5b69218cec08434a7eb458ba702c60e9abe3d7c82f1b26" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.CourtEffect.courtMayOrderVenueChange)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30382@RTC30382.199860925»
theorem «CA:30382@RTC30382.199860925» : Checked TaxLaw.StatutoryCases.«CA:30382@RTC30382.199860925» Registered.positions3339 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30382@RTC30382.199860925».rule.agrees⟩

namespace «CA:30383@RTC30383.199860926»
def site := TaxLaw.StatutoryCases.«CA:30383@RTC30383.199860926»
theorem version : site.anchor = { key := "CA:30383@RTC30383.199860926", digest := "d46c1f9926bb5f2662ac16e740f407be8e55207f9990c3cb604765fe2143d569" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralMustProsecuteCivilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30383@RTC30383.199860926»
theorem «CA:30383@RTC30383.199860926» : Checked TaxLaw.StatutoryCases.«CA:30383@RTC30383.199860926» Registered.positions3340 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30383@RTC30383.199860926».rule.agrees⟩

namespace «CA:30401@RTC30401.19591040»
def site := TaxLaw.StatutoryCases.«CA:30401@RTC30401.19591040»
theorem version : site.anchor = { key := "CA:30401@RTC30401.19591040", digest := "c1985b283f05b68ab7236615ca033cda4eb2c65a5b404b8ee08f56848c16d395" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, defendant := TaxLaw.CheckCalifornia.ProcessDefendant.state, conduct := TaxLaw.CheckCalifornia.Restraint.collectTax, agencyDeterminedTax := true, collectingPropertyTaxInBankruptcy := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { thisSectionForbidsIssuingRestraint := true, countyMayRequestReasonableAttorneyFees := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30401@RTC30401.19591040»
theorem «CA:30401@RTC30401.19591040» : Checked TaxLaw.StatutoryCases.«CA:30401@RTC30401.19591040» Registered.positions3342 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30401@RTC30401.19591040».rule.agrees⟩

namespace «CA:30407@RTC30407.19591040»
def site := TaxLaw.StatutoryCases.«CA:30407@RTC30407.19591040»
theorem version : site.anchor = { key := "CA:30407@RTC30407.19591040", digest := "60204b00fc9e9ee8f4c41d6cd61fa06737a06eab0a5804caa4ad6b77edee6453" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, defendant := TaxLaw.CheckCalifornia.DefendantAuthority.taxAgency, recoveryOfPaidItem := some (TaxLaw.CheckCalifornia.PaidItem.tax), rtcCauseOfAction := 0, payerId := 1, broughtById := 2, inNameOfId := 2, assignments := [{ assigneeId := 2, acquiredUnderlyingBusiness := false, succeededToInterestByAcquisition := false }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { assigneeBar := true, separateOtherPayerBar := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30407@RTC30407.19591040»
theorem «CA:30407@RTC30407.19591040» : Checked TaxLaw.StatutoryCases.«CA:30407@RTC30407.19591040» Registered.positions3348 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30407@RTC30407.19591040».rule.agrees⟩

namespace «CA:30456@RTC30456.1974610»
def site := TaxLaw.StatutoryCases.«CA:30456@RTC30456.1974610»
theorem version : site.anchor = { key := "CA:30456@RTC30456.1974610", digest := "f26c1a4ebe1b94067d101bcf11f84760abde70bfc94eb275753a61860a61ccb7" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, noticeRequiredInPart := true, partProvidesForMailOrService := true, specificMethodOtherwiseRequired := false, administrativeOrCourtProceeding := true, certifyingParty := TaxLaw.CheckCalifornia.Officer.agencyEmployee, methodStatedOnCertificate := TaxLaw.CheckCalifornia.Delivery.mail }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { primaFacieProofOfFactAndRegularity := true, mayMailOrServePersonallyLikeDeficiencyNotice := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30456@RTC30456.1974610»
theorem «CA:30456@RTC30456.1974610» : Checked TaxLaw.StatutoryCases.«CA:30456@RTC30456.1974610» Registered.positions3373 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30456@RTC30456.1974610».rule.agrees⟩

namespace «CA:30457.1@RTC30457.1.201410512»
def site := TaxLaw.StatutoryCases.«CA:30457.1@RTC30457.1.201410512»
theorem version : site.anchor = { key := "CA:30457.1@RTC30457.1.201410512", digest := "4aafc7dbc18eb2318b20b8cca00c5c075d658074b26b3d99aafb2bfec13d7056" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, charge := TaxLaw.CheckCalifornia.AuditCharge.taxedUnderPart, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30457.1@RTC30457.1.201410512»
theorem «CA:30457.1@RTC30457.1.201410512» : Checked TaxLaw.StatutoryCases.«CA:30457.1@RTC30457.1.201410512» Registered.positions3374 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30457.1@RTC30457.1.201410512».rule.agrees⟩

namespace «CA:30457.2@RTC30457.2.201410513»
def site := TaxLaw.StatutoryCases.«CA:30457.2@RTC30457.2.201410513»
theorem version : site.anchor = { key := "CA:30457.2@RTC30457.2.201410513", digest := "955e0e530151bcf488b88c0c63154799fbab506f826827d555bed720aff7c6e2" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, selectedByAgency := true, additionalCriteriaImposed := false, agencyIdentified := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactions, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionSchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], examinedForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.papers, TaxLaw.CheckCalifornia.AuditMaterial.records, TaxLaw.CheckCalifornia.AuditMaterial.equipment], madeAvailableForVerification := [TaxLaw.CheckCalifornia.AuditMaterial.computations] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { agencyMustIdentify := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactions, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionSchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], participantMustReviewForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.papers, TaxLaw.CheckCalifornia.AuditMaterial.records, TaxLaw.CheckCalifornia.AuditMaterial.equipment], participantMustMakeAvailable := [TaxLaw.CheckCalifornia.AuditMaterial.computations, TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.papers, TaxLaw.CheckCalifornia.AuditMaterial.records, TaxLaw.CheckCalifornia.AuditMaterial.equipment], agencyRequirementsIdentified := true, examinationComplete := true, disclosureComplete := false, sameInformationRequiredInOtherAudits := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30457.2@RTC30457.2.201410513»
theorem «CA:30457.2@RTC30457.2.201410513» : Checked TaxLaw.StatutoryCases.«CA:30457.2@RTC30457.2.201410513» Registered.positions3375 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30457.2@RTC30457.2.201410513».rule.agrees⟩

namespace «CA:30457.3@RTC30457.3.201410514»
def site := TaxLaw.StatutoryCases.«CA:30457.3@RTC30457.3.201410514»
theorem version : site.anchor = { key := "CA:30457.3@RTC30457.3.201410514", digest := "87586a0944786fb9f91739cea21040936ff7d4e29672640f427ba02707ec461f" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, assertedPowerUnderRTC := 30454, requested := TaxLaw.CheckCalifornia.AuditMaterial.records }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ReservedPower.managedAuditDoesNotLimitExamination 30454)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30457.3@RTC30457.3.201410514»
theorem «CA:30457.3@RTC30457.3.201410514» : Checked TaxLaw.StatutoryCases.«CA:30457.3@RTC30457.3.201410514» Registered.positions3376 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30457.3@RTC30457.3.201410514».rule.agrees⟩

namespace «CA:30457.4@RTC30457.4.201410515»
def site := TaxLaw.StatutoryCases.«CA:30457.4@RTC30457.4.201410515»
theorem version : site.anchor = { key := "CA:30457.4@RTC30457.4.201410515", digest := "b9a3d95cf0f31452e63d6c8f255a21a673a0cac42b13b2148a731655d62155e9" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, beganManagedAudit := true, completed := true, verifiedByAgency := true, agreementVoidedByAgency := false, failedRequirementNumbers := [], periodStart := 1, periodEnd := 90, liabilityDay := 90, unpaidCents := 10000, ordinaryAnnualBasisPoints := 900, instructedPaymentStart := 95, instructedPaymentEnd := 105 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { reducedRateHalfBasisPoints := some 900, mustPayLiabilityAndInterestWithin := some (95, 105), agencyMayResumeExaminationUnderLaw := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30457.4@RTC30457.4.201410515»
theorem «CA:30457.4@RTC30457.4.201410515» : Checked TaxLaw.StatutoryCases.«CA:30457.4@RTC30457.4.201410515» Registered.positions3377 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30457.4@RTC30457.4.201410515».rule.agrees⟩

namespace «CA:30457@RTC30457.201410511»
def site := TaxLaw.StatutoryCases.«CA:30457@RTC30457.201410511»
theorem version : site.anchor = { key := "CA:30457@RTC30457.201410511", digest := "8ec62071c91316d2fe4b10a098064bb5026b33e1c88c7ab3bb39f1fa71c1ccfa" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.cigarettes, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, charge := TaxLaw.CheckCalifornia.AuditCharge.taxedUnderPart, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:30457@RTC30457.201410511»
theorem «CA:30457@RTC30457.201410511» : Checked TaxLaw.StatutoryCases.«CA:30457@RTC30457.201410511» Registered.positions3378 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:30457@RTC30457.201410511».rule.agrees⟩

namespace «CA:31201@RTC31201.20175052»
def site := TaxLaw.StatutoryCases.«CA:31201@RTC31201.20175052»
theorem version : site.anchor = { key := "CA:31201@RTC31201.20175052", digest := "8655c569ad772ee31fa8a7158c7e9e6e78332b4403007425f3bbf3dbbf450791" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 13.7", designation := "Property Tax Reimbursement Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:31201@RTC31201.20175052»
theorem «CA:31201@RTC31201.20175052» : Checked TaxLaw.StatutoryCases.«CA:31201@RTC31201.20175052» Registered.positions3437 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:31201@RTC31201.20175052».rule.agrees⟩

namespace «CA:32001@RTC32001.19551842»
def site := TaxLaw.StatutoryCases.«CA:32001@RTC32001.19551842»
theorem version : site.anchor = { key := "CA:32001@RTC32001.19551842", digest := "45d955ac155718ffd3df17eca24167be7673cbb1db2e1104df706e557ac308e3" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 14", designation := "Alcoholic Beverage Tax Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32001@RTC32001.19551842»
theorem «CA:32001@RTC32001.19551842» : Checked TaxLaw.StatutoryCases.«CA:32001@RTC32001.19551842» Registered.positions3441 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32001@RTC32001.19551842».rule.agrees⟩

namespace «CA:32261@RTC32261.200092325»
def site := TaxLaw.StatutoryCases.«CA:32261@RTC32261.200092325»
theorem version : site.anchor = { key := "CA:32261@RTC32261.200092325", digest := "042c20589bc6187f8bc23f4081a2c1f2f22116c09715a656bdfe8ad12484fff2" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.alcohol, penaltySection := "32260", penaltySubdivision := "e", reliefSought := true, filedFactualStatementUnderPenaltyOfPerjury := true, agencyFoundReasonableCause := true, agencyFoundCircumstancesBeyondControl := true, agencyFoundOrdinaryCare := true, agencyFoundAbsenceOfWillfulNeglect := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustRelieveOnAgencyFindings := true, swornFactualStatementStillDueUnderThisSection := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32261@RTC32261.200092325»
theorem «CA:32261@RTC32261.200092325» : Checked TaxLaw.StatutoryCases.«CA:32261@RTC32261.200092325» Registered.positions3503 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32261@RTC32261.200092325».rule.agrees⟩

namespace «CA:32301.5@RTC32301.5.1967881»
def site := TaxLaw.StatutoryCases.«CA:32301.5@RTC32301.5.1967881»
theorem version : site.anchor = { key := "CA:32301.5@RTC32301.5.1967881", digest := "5fa335eb41e671d16167d40ebea97bcb49fe0e36d3919fb13bdaff93b104cba9" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.alcohol, kind := TaxLaw.CheckCalifornia.RequestKind.redetermination, written := true, specificGrounds := true, daysUntilOrderOrDecision := some 1 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { writingAndSpecificGroundsPresent := true, mayAmendToAddGrounds := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32301.5@RTC32301.5.1967881»
theorem «CA:32301.5@RTC32301.5.1967881» : Checked TaxLaw.StatutoryCases.«CA:32301.5@RTC32301.5.1967881» Registered.positions3512 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32301.5@RTC32301.5.1967881».rule.agrees⟩

namespace «CA:32301@RTC32301.1982454174»
def site := TaxLaw.StatutoryCases.«CA:32301@RTC32301.1982454174»
theorem version : site.anchor = { key := "CA:32301@RTC32301.1982454174", digest := "1a710f24e515c321e6a854a7f47608888676fafb7022b9abd9c8f340545a79a9" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.alcohol, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.other, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.PetitionDisposition.rightToPetition 132 false false)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32301@RTC32301.1982454174»
theorem «CA:32301@RTC32301.1982454174» : Checked TaxLaw.StatutoryCases.«CA:32301@RTC32301.1982454174» Registered.positions3513 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32301@RTC32301.1982454174».rule.agrees⟩

namespace «CA:32302@RTC32302.1967881»
def site := TaxLaw.StatutoryCases.«CA:32302@RTC32302.1967881»
theorem version : site.anchor = { key := "CA:32302@RTC32302.1967881", digest := "e0c4f5e5063cf1179ab87972974a256f27603b632311735a4e7a33e2f36b60bc" } := rfl
def input : site.rule.Facts := { request := { account := TaxLaw.CheckCalifornia.Account.alcohol, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.other, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }, noticeIssuedDay := 100, filedDay := 132, oralHearingRequestedInPetition := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustReconsider := true, grantOralHearingWithTimeAndPlaceNoticeDays := some 10, evidenceAndArgumentBeforeBoardOrRepresentative := false, notifyCommissionerToo := false, expresslyWritten := false, noticeMethodUnderRTC := none, mayContinueIfNecessary := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32302@RTC32302.1967881»
theorem «CA:32302@RTC32302.1967881» : Checked TaxLaw.StatutoryCases.«CA:32302@RTC32302.1967881» Registered.positions3514 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32302@RTC32302.1967881».rule.agrees⟩

namespace «CA:32304@RTC32304.1967881»
def site := TaxLaw.StatutoryCases.«CA:32304@RTC32304.1967881»
theorem version : site.anchor = { key := "CA:32304@RTC32304.1967881", digest := "7a1deec8589b426ce63b2d7dbb04f0e961653ab68371e278f0d727821c73d999" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.alcohol, orderOrDecisionOnRedetermination := true, insuranceDeficiencyAssessment := false, addressedToPetitioner := true, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, notice := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 100 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { statutoryFinalityDay := 130, thisSectionMakesResultingAssessmentPayableThen := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32304@RTC32304.1967881»
theorem «CA:32304@RTC32304.1967881» : Checked TaxLaw.StatutoryCases.«CA:32304@RTC32304.1967881» Registered.positions3516 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32304@RTC32304.1967881».rule.agrees⟩

namespace «CA:32305@RTC32305.1967881»
def site := TaxLaw.StatutoryCases.«CA:32305@RTC32305.1967881»
theorem version : site.anchor = { key := "CA:32305@RTC32305.1967881", digest := "42ce1351b9d83d7ea109eea458ae25c3811287f02c2577b79c4653986621c5a8" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.alcohol, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, finalDay := 130, consecutiveHolidaysStartingOnFinalDay := 2, principalCents := 50000, paidOrCreditedToPrincipal := [(132, 20000), (133, 30000)], asOfEndOfDay := 140 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { determinationDueInFullOnFinalityDay := 130, lastTimelyPaymentDay := 132, addedPenaltyTenthsOfCent := 30000, remittanceAndCopy := TaxLaw.CheckCalifornia.NoticeRemittance.noAdditionalDirectionHere }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32305@RTC32305.1967881»
theorem «CA:32305@RTC32305.1967881» : Checked TaxLaw.StatutoryCases.«CA:32305@RTC32305.1967881» Registered.positions3517 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32305@RTC32305.1967881».rule.agrees⟩

namespace «CA:32388@RTC32388.199610038»
def site := TaxLaw.StatutoryCases.«CA:32388@RTC32388.199610038»
theorem version : site.anchor = { key := "CA:32388@RTC32388.199610038", digest := "1f0f26bc838b2e224fb82c97597abe0bfd4a82064ed00bca3d941f835e501196" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.alcohol, debtorIsPartnership := true, writtenAgreement := true, titleToAllBusinessAssetsInPartnershipNameRequired := true, applicantFurnishedToAgencyAt := TaxLaw.CheckCalifornia.FurnishedAt.sellerPermitApplication }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.FirmProtection.preserveCorporations16307cAndD)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32388@RTC32388.199610038»
theorem «CA:32388@RTC32388.199610038» : Checked TaxLaw.StatutoryCases.«CA:32388@RTC32388.199610038» Registered.positions3544 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32388@RTC32388.199610038».rule.agrees⟩

namespace «CA:32406@RTC32406.19984207»
def site := TaxLaw.StatutoryCases.«CA:32406@RTC32406.19984207»
theorem version : site.anchor = { key := "CA:32406@RTC32406.19984207", digest := "80bb042e4c5b74b8e58b8e3bedf54e3cef8dcc4bc1cb941624d6941a73208c53" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.alcohol, overpaidCents := 2100, insurerOrSurplusLineBroker := true, agencyFoundIntentional := false, agencyFoundCareless := false, agencyFoundOutsideBonaFideOrderlyDischargeOfReasonablySupposedLiability := false, filedRefundClaim := true, claimantRequestedDeferral := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { allInterestOnOverpaymentForbidden := false, mayConditionDeferralOnWaiverLimitedToRequestedPeriod := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32406@RTC32406.19984207»
theorem «CA:32406@RTC32406.19984207» : Checked TaxLaw.StatutoryCases.«CA:32406@RTC32406.19984207» Registered.positions3557 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32406@RTC32406.19984207».rule.agrees⟩

namespace «CA:32411@RTC32411.19551842»
def site := TaxLaw.StatutoryCases.«CA:32411@RTC32411.19551842»
theorem version : site.anchor = { key := "CA:32411@RTC32411.19551842", digest := "79237ff828ce664cdc0c4a2c545c365f7198a6af6c8d7cb92a28a320ca947d79" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.alcohol, defendant := TaxLaw.CheckCalifornia.ProcessDefendant.state, conduct := TaxLaw.CheckCalifornia.Restraint.collectTax, agencyDeterminedTax := true, collectingPropertyTaxInBankruptcy := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { thisSectionForbidsIssuingRestraint := true, countyMayRequestReasonableAttorneyFees := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32411@RTC32411.19551842»
theorem «CA:32411@RTC32411.19551842» : Checked TaxLaw.StatutoryCases.«CA:32411@RTC32411.19551842» Registered.positions3559 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32411@RTC32411.19551842».rule.agrees⟩

namespace «CA:32416@RTC32416.19551842»
def site := TaxLaw.StatutoryCases.«CA:32416@RTC32416.19551842»
theorem version : site.anchor = { key := "CA:32416@RTC32416.19551842", digest := "c962edf8cc8f3a504928499f62d46b5a55ff3dd35f8d7c0ecdcf82ab24028f6b" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.alcohol, judgmentForPlaintiff := true, judgmentAgainstFTB := false, rtcCauseOfAction := 0, awardedCents := 10000, status := TaxLaw.CheckCalifornia.TaxpayerStatus.normal, balances := [{ account := TaxLaw.CheckCalifornia.Account.alcohol, category := TaxLaw.CheckCalifornia.DebtKind.otherTax, dueCents := 2000, payable := true }, { account := TaxLaw.CheckCalifornia.Account.alcohol, category := TaxLaw.CheckCalifornia.DebtKind.interest, dueCents := 200, payable := true }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { creditFirstCents := 2000, refundBalanceCents := 8000, refundTo := TaxLaw.CheckCalifornia.TaxRecipient.plaintiff, thisSectionRequiresTreasurerOnControllerWarrant := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32416@RTC32416.19551842»
theorem «CA:32416@RTC32416.19551842» : Checked TaxLaw.StatutoryCases.«CA:32416@RTC32416.19551842» Registered.positions3564 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32416@RTC32416.19551842».rule.agrees⟩

namespace «CA:32418@RTC32418.19551842»
def site := TaxLaw.StatutoryCases.«CA:32418@RTC32418.19551842»
theorem version : site.anchor = { key := "CA:32418@RTC32418.19551842", digest := "8b72dce8fe4511926d5b5e734275e43605f638ccae932ee12ba916f9c3366f60" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.alcohol, defendant := TaxLaw.CheckCalifornia.DefendantAuthority.taxAgency, recoveryOfPaidItem := some (TaxLaw.CheckCalifornia.PaidItem.tax), rtcCauseOfAction := 0, payerId := 1, broughtById := 2, inNameOfId := 2, assignments := [{ assigneeId := 2, acquiredUnderlyingBusiness := false, succeededToInterestByAcquisition := false }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { assigneeBar := true, separateOtherPayerBar := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32418@RTC32418.19551842»
theorem «CA:32418@RTC32418.19551842» : Checked TaxLaw.StatutoryCases.«CA:32418@RTC32418.19551842» Registered.positions3566 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32418@RTC32418.19551842».rule.agrees⟩

namespace «CA:32432@RTC32432.199860929»
def site := TaxLaw.StatutoryCases.«CA:32432@RTC32432.199860929»
theorem version : site.anchor = { key := "CA:32432@RTC32432.199860929", digest := "e9d2f99e4e0aa9fae522beac8fcb95c20ba7cc9600cc98e7d02513bcf7688145" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.alcohol, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.CourtEffect.courtMayOrderVenueChange)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32432@RTC32432.199860929»
theorem «CA:32432@RTC32432.199860929» : Checked TaxLaw.StatutoryCases.«CA:32432@RTC32432.199860929» Registered.positions3569 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32432@RTC32432.199860929».rule.agrees⟩

namespace «CA:32433@RTC32433.199860930»
def site := TaxLaw.StatutoryCases.«CA:32433@RTC32433.199860930»
theorem version : site.anchor = { key := "CA:32433@RTC32433.199860930", digest := "50ca67820fb91acbb1c1663012f306df9a18b17eade110cce17451910d540e96" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.alcohol, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralMustProsecuteCivilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32433@RTC32433.199860930»
theorem «CA:32433@RTC32433.199860930» : Checked TaxLaw.StatutoryCases.«CA:32433@RTC32433.199860930» Registered.positions3570 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32433@RTC32433.199860930».rule.agrees⟩

namespace «CA:32456@RTC32456.1974610»
def site := TaxLaw.StatutoryCases.«CA:32456@RTC32456.1974610»
theorem version : site.anchor = { key := "CA:32456@RTC32456.1974610", digest := "cc5a6d4b9b4f20401596e09b850fef197a0648410229d3d5435d3d3b02b5b2b1" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.alcohol, noticeRequiredInPart := true, partProvidesForMailOrService := true, specificMethodOtherwiseRequired := false, administrativeOrCourtProceeding := true, certifyingParty := TaxLaw.CheckCalifornia.Officer.agencyEmployee, methodStatedOnCertificate := TaxLaw.CheckCalifornia.Delivery.mail }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { primaFacieProofOfFactAndRegularity := true, mayMailOrServePersonallyLikeDeficiencyNotice := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32456@RTC32456.1974610»
theorem «CA:32456@RTC32456.1974610» : Checked TaxLaw.StatutoryCases.«CA:32456@RTC32456.1974610» Registered.positions3579 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32456@RTC32456.1974610».rule.agrees⟩

namespace «CA:32458.1@RTC32458.1.201410517»
def site := TaxLaw.StatutoryCases.«CA:32458.1@RTC32458.1.201410517»
theorem version : site.anchor = { key := "CA:32458.1@RTC32458.1.201410517", digest := "42b2f3ecc18d29f4be9008522373172381188aa2d2042b9a2ac3db57dfc851c4" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.alcohol, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, charge := TaxLaw.CheckCalifornia.AuditCharge.taxedUnderPart, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32458.1@RTC32458.1.201410517»
theorem «CA:32458.1@RTC32458.1.201410517» : Checked TaxLaw.StatutoryCases.«CA:32458.1@RTC32458.1.201410517» Registered.positions3583 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32458.1@RTC32458.1.201410517».rule.agrees⟩

namespace «CA:32458.2@RTC32458.2.201410518»
def site := TaxLaw.StatutoryCases.«CA:32458.2@RTC32458.2.201410518»
theorem version : site.anchor = { key := "CA:32458.2@RTC32458.2.201410518", digest := "f33aa88200f741c02b315c4d6bcfe7334da8c82d3b9e739e3dbad6fe34dca7a7" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.alcohol, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, selectedByAgency := true, additionalCriteriaImposed := false, agencyIdentified := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactions, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionSchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], examinedForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], madeAvailableForVerification := [TaxLaw.CheckCalifornia.AuditMaterial.computations] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { agencyMustIdentify := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactions, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionSchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], participantMustReviewForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], participantMustMakeAvailable := [TaxLaw.CheckCalifornia.AuditMaterial.computations, TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], agencyRequirementsIdentified := true, examinationComplete := true, disclosureComplete := false, sameInformationRequiredInOtherAudits := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32458.2@RTC32458.2.201410518»
theorem «CA:32458.2@RTC32458.2.201410518» : Checked TaxLaw.StatutoryCases.«CA:32458.2@RTC32458.2.201410518» Registered.positions3584 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32458.2@RTC32458.2.201410518».rule.agrees⟩

namespace «CA:32458.3@RTC32458.3.201410519»
def site := TaxLaw.StatutoryCases.«CA:32458.3@RTC32458.3.201410519»
theorem version : site.anchor = { key := "CA:32458.3@RTC32458.3.201410519", digest := "387dadc44188f6974d2f90228bfd2db2bf63250d7cae24c8c7ad8966ec3b3743" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.alcohol, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, assertedPowerUnderRTC := 32453, requested := TaxLaw.CheckCalifornia.AuditMaterial.records }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ReservedPower.managedAuditDoesNotLimitExamination 32453)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32458.3@RTC32458.3.201410519»
theorem «CA:32458.3@RTC32458.3.201410519» : Checked TaxLaw.StatutoryCases.«CA:32458.3@RTC32458.3.201410519» Registered.positions3585 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32458.3@RTC32458.3.201410519».rule.agrees⟩

namespace «CA:32458.4@RTC32458.4.201410520»
def site := TaxLaw.StatutoryCases.«CA:32458.4@RTC32458.4.201410520»
theorem version : site.anchor = { key := "CA:32458.4@RTC32458.4.201410520", digest := "ead8134166ee03d71bf4c1899b383279909a716d7d16c123f01ab06336771304" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.alcohol, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, beganManagedAudit := true, completed := true, verifiedByAgency := true, agreementVoidedByAgency := false, failedRequirementNumbers := [], periodStart := 1, periodEnd := 90, liabilityDay := 90, unpaidCents := 10000, ordinaryAnnualBasisPoints := 900, instructedPaymentStart := 95, instructedPaymentEnd := 105 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { reducedRateHalfBasisPoints := some 900, mustPayLiabilityAndInterestWithin := some (95, 105), agencyMayResumeExaminationUnderLaw := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32458.4@RTC32458.4.201410520»
theorem «CA:32458.4@RTC32458.4.201410520» : Checked TaxLaw.StatutoryCases.«CA:32458.4@RTC32458.4.201410520» Registered.positions3586 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32458.4@RTC32458.4.201410520».rule.agrees⟩

namespace «CA:32458@RTC32458.201410516»
def site := TaxLaw.StatutoryCases.«CA:32458@RTC32458.201410516»
theorem version : site.anchor = { key := "CA:32458@RTC32458.201410516", digest := "48a91ece1d7850d92f74bfe50dc165e4a112fb646104cdb85b4958b93652c73f" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.alcohol, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, charge := TaxLaw.CheckCalifornia.AuditCharge.taxedUnderPart, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:32458@RTC32458.201410516»
theorem «CA:32458@RTC32458.201410516» : Checked TaxLaw.StatutoryCases.«CA:32458@RTC32458.201410516» Registered.positions3587 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:32458@RTC32458.201410516».rule.agrees⟩

namespace «CA:38101@RTC38101.1976176»
def site := TaxLaw.StatutoryCases.«CA:38101@RTC38101.1976176»
theorem version : site.anchor = { key := "CA:38101@RTC38101.1976176", digest := "1588a8c6c39578aeea777f98369b6dc4d750abf6fad1dd5b5c2fc13b66dceff0" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 18.5", designation := "Timber Yield Tax Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38101@RTC38101.1976176»
theorem «CA:38101@RTC38101.1976176» : Checked TaxLaw.StatutoryCases.«CA:38101@RTC38101.1976176» Registered.positions3813 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38101@RTC38101.1976176».rule.agrees⟩

namespace «CA:38414@RTC38414.1976176»
def site := TaxLaw.StatutoryCases.«CA:38414@RTC38414.1976176»
theorem version : site.anchor = { key := "CA:38414@RTC38414.1976176", digest := "ae6a522655481bda58ff7a371231a817f0000e5189193cd17c458ce574e269c1" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, determinationOrAssessmentMade := true, commissionerProposalSection := none, deficiencyComponentsCents := [(1, { negligentOrNeglectful := true, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }), (9999, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false })], firstSalesAudit := false, evidenceExcludesGoodFaithReasonableReportingBelief := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { hundredthsOfCent := 100000, expresslyCumulative := false, regulation1703GenerallyOmitOnFirstAudit := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38414@RTC38414.1976176»
theorem «CA:38414@RTC38414.1976176» : Checked TaxLaw.StatutoryCases.«CA:38414@RTC38414.1976176» Registered.positions3841 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38414@RTC38414.1976176».rule.agrees⟩

namespace «CA:38415@RTC38415.1976176»
def site := TaxLaw.StatutoryCases.«CA:38415@RTC38415.1976176»
theorem version : site.anchor = { key := "CA:38415@RTC38415.1976176", digest := "84f9a56d8707e2423829a348f5f683cc5dcb58f2395afa598a4135a8dc9b4861" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, determinationOrAssessmentMade := true, commissionerProposalSection := none, deficiencyComponentsCents := [(1, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := true, intentToDefraud := true, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }), (9999, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false })], firstSalesAudit := false, evidenceExcludesGoodFaithReasonableReportingBelief := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { hundredthsOfCent := 250000, expresslyCumulative := false, regulation1703GenerallyOmitOnFirstAudit := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38415@RTC38415.1976176»
theorem «CA:38415@RTC38415.1976176» : Checked TaxLaw.StatutoryCases.«CA:38415@RTC38415.1976176» Registered.positions3842 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38415@RTC38415.1976176».rule.agrees⟩

namespace «CA:38416@RTC38416.202449955»
def site := TaxLaw.StatutoryCases.«CA:38416@RTC38416.202449955»
theorem version : site.anchor = { key := "CA:38416@RTC38416.202449955", digest := "79303f1b720608a4944b2c5bebb0c6ba13a1f5d096963fbd89f8c973c91414e6" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.deficiency, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [TaxLaw.CheckCalifornia.ServiceComponent.determination], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38416@RTC38416.202449955»
theorem «CA:38416@RTC38416.202449955» : Checked TaxLaw.StatutoryCases.«CA:38416@RTC38416.202449955» Registered.positions3843 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38416@RTC38416.202449955».rule.agrees⟩

namespace «CA:38424@RTC38424.1976176»
def site := TaxLaw.StatutoryCases.«CA:38424@RTC38424.1976176»
theorem version : site.anchor = { key := "CA:38424@RTC38424.1976176", digest := "8f066f2ff83b0a7f59246d4c83c70d364a4bb49e16efbff833379f72be17e57d" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, party := TaxLaw.CheckCalifornia.OmissionParty.other, requiredReturnOrReport := TaxLaw.CheckCalifornia.FilingStatus.neglectedOrRefused, cause := { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := true, intentToDefraud := true, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }, assessedTaxOrFeeCents := 10001, otherNonPenaltyAmountRequiredCents := 0 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { additionalHundredthsOfCent := 250025, cumulativeWithBasePenaltyUnderRTC := 38421 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38424@RTC38424.1976176»
theorem «CA:38424@RTC38424.1976176» : Checked TaxLaw.StatutoryCases.«CA:38424@RTC38424.1976176» Registered.positions3851 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38424@RTC38424.1976176».rule.agrees⟩

namespace «CA:38425@RTC38425.202449959»
def site := TaxLaw.StatutoryCases.«CA:38425@RTC38425.202449959»
theorem version : site.anchor = { key := "CA:38425@RTC38425.202449959", digest := "1e2f346c615fb66b2f3b387476d7b93ae8e2db58c6ad4c0bb5f6d4700ccd3142" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.nonfilingEstimate, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [TaxLaw.CheckCalifornia.ServiceComponent.estimate, TaxLaw.CheckCalifornia.ServiceComponent.determination, TaxLaw.CheckCalifornia.ServiceComponent.penalty], servePromptlyAfterDetermination := true, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38425@RTC38425.202449959»
theorem «CA:38425@RTC38425.202449959» : Checked TaxLaw.StatutoryCases.«CA:38425@RTC38425.202449959» Registered.positions3852 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38425@RTC38425.202449959».rule.agrees⟩

namespace «CA:38434@RTC38434.202449960»
def site := TaxLaw.StatutoryCases.«CA:38434@RTC38434.202449960»
theorem version : site.anchor = { key := "CA:38434@RTC38434.202449960", digest := "5450e2d9797151ae6b9d6ae2dda6bf807d8ff71ecd622f3a12d9df8091bb6759" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.jeopardyArticle, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38434@RTC38434.202449960»
theorem «CA:38434@RTC38434.202449960» : Checked TaxLaw.StatutoryCases.«CA:38434@RTC38434.202449960» Registered.positions3856 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38434@RTC38434.202449960».rule.agrees⟩

namespace «CA:38441@RTC38441.1976176»
def site := TaxLaw.StatutoryCases.«CA:38441@RTC38441.1976176»
theorem version : site.anchor = { key := "CA:38441@RTC38441.1976176", digest := "c5fb4f23dd51c6b01cd74f1cd61a4f324e8a5167d9a52e4cc2b2f6d5eb67eb4c" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.other, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.PetitionDisposition.rightToPetition 132 false false)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38441@RTC38441.1976176»
theorem «CA:38441@RTC38441.1976176» : Checked TaxLaw.StatutoryCases.«CA:38441@RTC38441.1976176» Registered.positions3858 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38441@RTC38441.1976176».rule.agrees⟩

namespace «CA:38442@RTC38442.1976176»
def site := TaxLaw.StatutoryCases.«CA:38442@RTC38442.1976176»
theorem version : site.anchor = { key := "CA:38442@RTC38442.1976176", digest := "c0b1bef30daee91cdc5124d8121d817f5245699aed997e40736bfef0afbe08da" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, kind := TaxLaw.CheckCalifornia.RequestKind.redetermination, written := true, specificGrounds := true, daysUntilOrderOrDecision := some 1 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { writingAndSpecificGroundsPresent := true, mayAmendToAddGrounds := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38442@RTC38442.1976176»
theorem «CA:38442@RTC38442.1976176» : Checked TaxLaw.StatutoryCases.«CA:38442@RTC38442.1976176» Registered.positions3859 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38442@RTC38442.1976176».rule.agrees⟩

namespace «CA:38443@RTC38443.1976176»
def site := TaxLaw.StatutoryCases.«CA:38443@RTC38443.1976176»
theorem version : site.anchor = { key := "CA:38443@RTC38443.1976176", digest := "108ee55584855109f872f531e24c61114d9686fb467af50f1f3f5cc946cdfcf3" } := rfl
def input : site.rule.Facts := { request := { account := TaxLaw.CheckCalifornia.Account.timber, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.other, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }, noticeIssuedDay := 100, filedDay := 132, oralHearingRequestedInPetition := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustReconsider := true, grantOralHearingWithTimeAndPlaceNoticeDays := some 10, evidenceAndArgumentBeforeBoardOrRepresentative := false, notifyCommissionerToo := false, expresslyWritten := false, noticeMethodUnderRTC := none, mayContinueIfNecessary := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38443@RTC38443.1976176»
theorem «CA:38443@RTC38443.1976176» : Checked TaxLaw.StatutoryCases.«CA:38443@RTC38443.1976176» Registered.positions3860 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38443@RTC38443.1976176».rule.agrees⟩

namespace «CA:38445@RTC38445.1976176»
def site := TaxLaw.StatutoryCases.«CA:38445@RTC38445.1976176»
theorem version : site.anchor = { key := "CA:38445@RTC38445.1976176", digest := "1b0c8862fba7341a7e6d8e50ab46b218d82b6e759390a2532dd4f3c5a045c23a" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, orderOrDecisionOnRedetermination := true, insuranceDeficiencyAssessment := false, addressedToPetitioner := true, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, notice := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 100 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { statutoryFinalityDay := 130, thisSectionMakesResultingAssessmentPayableThen := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38445@RTC38445.1976176»
theorem «CA:38445@RTC38445.1976176» : Checked TaxLaw.StatutoryCases.«CA:38445@RTC38445.1976176» Registered.positions3862 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38445@RTC38445.1976176».rule.agrees⟩

namespace «CA:38446@RTC38446.1976176»
def site := TaxLaw.StatutoryCases.«CA:38446@RTC38446.1976176»
theorem version : site.anchor = { key := "CA:38446@RTC38446.1976176", digest := "e48e8b6659686c5ccb0ca315fbe74570cc892968a8991978217766c60601380c" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, finalDay := 130, consecutiveHolidaysStartingOnFinalDay := 2, principalCents := 50000, paidOrCreditedToPrincipal := [(132, 20000), (133, 30000)], asOfEndOfDay := 140 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { determinationDueInFullOnFinalityDay := 130, lastTimelyPaymentDay := 132, addedPenaltyTenthsOfCent := 30000, remittanceAndCopy := TaxLaw.CheckCalifornia.NoticeRemittance.noAdditionalDirectionHere }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38446@RTC38446.1976176»
theorem «CA:38446@RTC38446.1976176» : Checked TaxLaw.StatutoryCases.«CA:38446@RTC38446.1976176» Registered.positions3863 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38446@RTC38446.1976176».rule.agrees⟩

namespace «CA:38447@RTC38447.202449961»
def site := TaxLaw.StatutoryCases.«CA:38447@RTC38447.202449961»
theorem version : site.anchor = { key := "CA:38447@RTC38447.202449961", digest := "2fa7b167dc3b3c88026a59f2f6bf537e71a6c17302f40c282840771f270a2977" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.redeterminationArticle, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38447@RTC38447.202449961»
theorem «CA:38447@RTC38447.202449961» : Checked TaxLaw.StatutoryCases.«CA:38447@RTC38447.202449961» Registered.positions3864 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38447@RTC38447.202449961».rule.agrees⟩

namespace «CA:38512@RTC38512.1976176»
def site := TaxLaw.StatutoryCases.«CA:38512@RTC38512.1976176»
theorem version : site.anchor = { key := "CA:38512@RTC38512.1976176", digest := "7d76e37d9abdc08cc0272c1dd7596825787e3e9ca6203193af4732db32f0f3d2" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.collectDelinquency, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralMustProsecuteCivilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38512@RTC38512.1976176»
theorem «CA:38512@RTC38512.1976176» : Checked TaxLaw.StatutoryCases.«CA:38512@RTC38512.1976176» Registered.positions3880 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38512@RTC38512.1976176».rule.agrees⟩

namespace «CA:38513@RTC38513.1976176»
def site := TaxLaw.StatutoryCases.«CA:38513@RTC38513.1976176»
theorem version : site.anchor = { key := "CA:38513@RTC38513.1976176", digest := "7526f7a52aa7c3a2de3bf85c1a64b98238302a996671a0f9671ba6618e4b6b36" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.collectDelinquency, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.mayAttachWithoutPriorBondOrAffidavit)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38513@RTC38513.1976176»
theorem «CA:38513@RTC38513.1976176» : Checked TaxLaw.StatutoryCases.«CA:38513@RTC38513.1976176» Registered.positions3881 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38513@RTC38513.1976176».rule.agrees⟩

namespace «CA:38576@RTC38576.199610039»
def site := TaxLaw.StatutoryCases.«CA:38576@RTC38576.199610039»
theorem version : site.anchor = { key := "CA:38576@RTC38576.199610039", digest := "79acfe9db410cb8e4ee3135b385386ad5119d855b36ff3fd3b778bd936d8bb57" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, debtorIsPartnership := true, writtenAgreement := true, titleToAllBusinessAssetsInPartnershipNameRequired := true, applicantFurnishedToAgencyAt := TaxLaw.CheckCalifornia.FurnishedAt.timberOwnerRegistration }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.FirmProtection.preserveCorporations16307cAndD)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38576@RTC38576.199610039»
theorem «CA:38576@RTC38576.199610039» : Checked TaxLaw.StatutoryCases.«CA:38576@RTC38576.199610039» Registered.positions3908 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38576@RTC38576.199610039».rule.agrees⟩

namespace «CA:38603@RTC38603.1976176»
def site := TaxLaw.StatutoryCases.«CA:38603@RTC38603.1976176»
theorem version : site.anchor = { key := "CA:38603@RTC38603.1976176", digest := "f639abb1b6373bd2ff849ab63cbaeadd9ba90585cea5259abccea423e7f4a688" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, kind := TaxLaw.CheckCalifornia.RequestKind.taxRefund, inWriting := true, identifiesSpecificGrounds := true, signature := TaxLaw.CheckCalifornia.Signature.claimant, classMembers := [] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ClaimForm.meetsThisSectionsForm)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38603@RTC38603.1976176»
theorem «CA:38603@RTC38603.1976176» : Checked TaxLaw.StatutoryCases.«CA:38603@RTC38603.1976176» Registered.positions3914 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38603@RTC38603.1976176».rule.agrees⟩

namespace «CA:38607@RTC38607.1976176»
def site := TaxLaw.StatutoryCases.«CA:38607@RTC38607.1976176»
theorem version : site.anchor = { key := "CA:38607@RTC38607.1976176", digest := "7f41bc8e495bf3a5e9dcb036beedfe65840a4b20553e76fd7b9c8062363a40bb" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, overpaidCents := 2100, insurerOrSurplusLineBroker := true, agencyFoundIntentional := false, agencyFoundCareless := false, agencyFoundOutsideBonaFideOrderlyDischargeOfReasonablySupposedLiability := false, filedRefundClaim := true, claimantRequestedDeferral := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { allInterestOnOverpaymentForbidden := false, mayConditionDeferralOnWaiverLimitedToRequestedPeriod := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38607@RTC38607.1976176»
theorem «CA:38607@RTC38607.1976176» : Checked TaxLaw.StatutoryCases.«CA:38607@RTC38607.1976176» Registered.positions3918 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38607@RTC38607.1976176».rule.agrees⟩

namespace «CA:38611@RTC38611.1976176»
def site := TaxLaw.StatutoryCases.«CA:38611@RTC38611.1976176»
theorem version : site.anchor = { key := "CA:38611@RTC38611.1976176", digest := "2cd618be759c6ce576b91ade9d0b3cb55b870b2c95cc495616793fa628826fb4" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, defendant := TaxLaw.CheckCalifornia.ProcessDefendant.state, conduct := TaxLaw.CheckCalifornia.Restraint.collectTax, agencyDeterminedTax := true, collectingPropertyTaxInBankruptcy := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { thisSectionForbidsIssuingRestraint := true, countyMayRequestReasonableAttorneyFees := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38611@RTC38611.1976176»
theorem «CA:38611@RTC38611.1976176» : Checked TaxLaw.StatutoryCases.«CA:38611@RTC38611.1976176» Registered.positions3919 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38611@RTC38611.1976176».rule.agrees⟩

namespace «CA:38615@RTC38615.1976176»
def site := TaxLaw.StatutoryCases.«CA:38615@RTC38615.1976176»
theorem version : site.anchor = { key := "CA:38615@RTC38615.1976176", digest := "7dd997a923bfb60b9b92009dd76567d8682cfd5795b46cf54efbe0b7cadec748" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, judgmentForPlaintiff := true, judgmentAgainstFTB := false, rtcCauseOfAction := 0, awardedCents := 10000, status := TaxLaw.CheckCalifornia.TaxpayerStatus.normal, balances := [{ account := TaxLaw.CheckCalifornia.Account.timber, category := TaxLaw.CheckCalifornia.DebtKind.timberYieldOrReserveTax, dueCents := 2000, payable := true }, { account := TaxLaw.CheckCalifornia.Account.timber, category := TaxLaw.CheckCalifornia.DebtKind.interest, dueCents := 200, payable := true }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { creditFirstCents := 2000, refundBalanceCents := 8000, refundTo := TaxLaw.CheckCalifornia.TaxRecipient.plaintiff, thisSectionRequiresTreasurerOnControllerWarrant := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38615@RTC38615.1976176»
theorem «CA:38615@RTC38615.1976176» : Checked TaxLaw.StatutoryCases.«CA:38615@RTC38615.1976176» Registered.positions3923 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38615@RTC38615.1976176».rule.agrees⟩

namespace «CA:38617@RTC38617.1976176»
def site := TaxLaw.StatutoryCases.«CA:38617@RTC38617.1976176»
theorem version : site.anchor = { key := "CA:38617@RTC38617.1976176", digest := "8c38345585c0397122e6126abb7760d44ff9c7a93c17e76dd0d0385bc36c26e0" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, defendant := TaxLaw.CheckCalifornia.DefendantAuthority.taxAgency, recoveryOfPaidItem := some (TaxLaw.CheckCalifornia.PaidItem.tax), rtcCauseOfAction := 0, payerId := 1, broughtById := 2, inNameOfId := 2, assignments := [{ assigneeId := 2, acquiredUnderlyingBusiness := false, succeededToInterestByAcquisition := false }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { assigneeBar := true, separateOtherPayerBar := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38617@RTC38617.1976176»
theorem «CA:38617@RTC38617.1976176» : Checked TaxLaw.StatutoryCases.«CA:38617@RTC38617.1976176» Registered.positions3925 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38617@RTC38617.1976176».rule.agrees⟩

namespace «CA:38622@RTC38622.1976176»
def site := TaxLaw.StatutoryCases.«CA:38622@RTC38622.1976176»
theorem version : site.anchor = { key := "CA:38622@RTC38622.1976176", digest := "7ff180e3031117c3954ee043ac6dcfd43542a58d13c86022cd8259e2867c221d" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.trialInSacramento)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38622@RTC38622.1976176»
theorem «CA:38622@RTC38622.1976176» : Checked TaxLaw.StatutoryCases.«CA:38622@RTC38622.1976176» Registered.positions3927 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38622@RTC38622.1976176».rule.agrees⟩

namespace «CA:38623@RTC38623.1976176»
def site := TaxLaw.StatutoryCases.«CA:38623@RTC38623.1976176»
theorem version : site.anchor = { key := "CA:38623@RTC38623.1976176", digest := "ac2a87a5d0310ca958b0b589f0351832cc2be54a5881533768710a53fa23977e" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.timber, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralMustProsecuteCivilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:38623@RTC38623.1976176»
theorem «CA:38623@RTC38623.1976176» : Checked TaxLaw.StatutoryCases.«CA:38623@RTC38623.1976176» Registered.positions3928 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:38623@RTC38623.1976176».rule.agrees⟩

namespace «CA:40001@RTC40001.1974991»
def site := TaxLaw.StatutoryCases.«CA:40001@RTC40001.1974991»
theorem version : site.anchor = { key := "CA:40001@RTC40001.1974991", digest := "49ce8bbe08d664a2d39a1d574076bdcebf4399bc5b2745059ea5b7415673453c" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 19", designation := "Energy Resources Surcharge Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40001@RTC40001.1974991»
theorem «CA:40001@RTC40001.1974991» : Checked TaxLaw.StatutoryCases.«CA:40001@RTC40001.1974991» Registered.positions3975 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40001@RTC40001.1974991».rule.agrees⟩

namespace «CA:40068@RTC40068.200092329»
def site := TaxLaw.StatutoryCases.«CA:40068@RTC40068.200092329»
theorem version : site.anchor = { key := "CA:40068@RTC40068.200092329", digest := "726a9b9396fd7a25e6a69fd5ac718757115402f420c93458dcae5ee48538d27e" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, penaltySection := "40067", penaltySubdivision := "e", reliefSought := true, filedFactualStatementUnderPenaltyOfPerjury := true, agencyFoundReasonableCause := true, agencyFoundCircumstancesBeyondControl := true, agencyFoundOrdinaryCare := true, agencyFoundAbsenceOfWillfulNeglect := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustRelieveOnAgencyFindings := true, swornFactualStatementStillDueUnderThisSection := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40068@RTC40068.200092329»
theorem «CA:40068@RTC40068.200092329» : Checked TaxLaw.StatutoryCases.«CA:40068@RTC40068.200092329» Registered.positions4013 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40068@RTC40068.200092329».rule.agrees⟩

namespace «CA:40074@RTC40074.1974991»
def site := TaxLaw.StatutoryCases.«CA:40074@RTC40074.1974991»
theorem version : site.anchor = { key := "CA:40074@RTC40074.1974991", digest := "04cc842dde221eb61e042e19910e24850a2b41879d0ba2964eadf2a6bc8595a8" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, determinationOrAssessmentMade := true, commissionerProposalSection := none, deficiencyComponentsCents := [(1, { negligentOrNeglectful := true, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }), (9999, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false })], firstSalesAudit := false, evidenceExcludesGoodFaithReasonableReportingBelief := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { hundredthsOfCent := 100000, expresslyCumulative := false, regulation1703GenerallyOmitOnFirstAudit := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40074@RTC40074.1974991»
theorem «CA:40074@RTC40074.1974991» : Checked TaxLaw.StatutoryCases.«CA:40074@RTC40074.1974991» Registered.positions4019 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40074@RTC40074.1974991».rule.agrees⟩

namespace «CA:40075@RTC40075.1974991»
def site := TaxLaw.StatutoryCases.«CA:40075@RTC40075.1974991»
theorem version : site.anchor = { key := "CA:40075@RTC40075.1974991", digest := "517cb327446c2004d23f41e353d725fa9a41534464baeb08ac9e497c9e65bb53" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, determinationOrAssessmentMade := true, commissionerProposalSection := none, deficiencyComponentsCents := [(1, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := true, intentToDefraud := true, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }), (9999, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false })], firstSalesAudit := false, evidenceExcludesGoodFaithReasonableReportingBelief := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { hundredthsOfCent := 250000, expresslyCumulative := false, regulation1703GenerallyOmitOnFirstAudit := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40075@RTC40075.1974991»
theorem «CA:40075@RTC40075.1974991» : Checked TaxLaw.StatutoryCases.«CA:40075@RTC40075.1974991» Registered.positions4020 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40075@RTC40075.1974991».rule.agrees⟩

namespace «CA:40076@RTC40076.202449965»
def site := TaxLaw.StatutoryCases.«CA:40076@RTC40076.202449965»
theorem version : site.anchor = { key := "CA:40076@RTC40076.202449965", digest := "855ae78116d1e7cec5b7bf65f1f8ae0aa0dad853f77f775b8d76b16534d6912a" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.deficiency, recipient := TaxLaw.CheckCalifornia.NoticeParty.electricUtility, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [TaxLaw.CheckCalifornia.ServiceComponent.determination], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40076@RTC40076.202449965»
theorem «CA:40076@RTC40076.202449965» : Checked TaxLaw.StatutoryCases.«CA:40076@RTC40076.202449965» Registered.positions4021 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40076@RTC40076.202449965».rule.agrees⟩

namespace «CA:40084@RTC40084.1974991»
def site := TaxLaw.StatutoryCases.«CA:40084@RTC40084.1974991»
theorem version : site.anchor = { key := "CA:40084@RTC40084.1974991", digest := "e07b5d857a57a539acd0268d9b882e21956cfedb89151bc7f1b05abe41ffcffa" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, party := TaxLaw.CheckCalifornia.OmissionParty.other, requiredReturnOrReport := TaxLaw.CheckCalifornia.FilingStatus.neglectedOrRefused, cause := { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := true, intentToDefraud := true, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }, assessedTaxOrFeeCents := 10001, otherNonPenaltyAmountRequiredCents := 0 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { additionalHundredthsOfCent := 250025, cumulativeWithBasePenaltyUnderRTC := 40081 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40084@RTC40084.1974991»
theorem «CA:40084@RTC40084.1974991» : Checked TaxLaw.StatutoryCases.«CA:40084@RTC40084.1974991» Registered.positions4028 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40084@RTC40084.1974991».rule.agrees⟩

namespace «CA:40085@RTC40085.202449969»
def site := TaxLaw.StatutoryCases.«CA:40085@RTC40085.202449969»
theorem version : site.anchor = { key := "CA:40085@RTC40085.202449969", digest := "dea7633eae45c28e2d14dd06a0fef3067765a73f6cd1d20e19f2cc80df69fdcc" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.nonfilingEstimate, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [TaxLaw.CheckCalifornia.ServiceComponent.estimate, TaxLaw.CheckCalifornia.ServiceComponent.determination, TaxLaw.CheckCalifornia.ServiceComponent.penalty], servePromptlyAfterDetermination := true, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40085@RTC40085.202449969»
theorem «CA:40085@RTC40085.202449969» : Checked TaxLaw.StatutoryCases.«CA:40085@RTC40085.202449969» Registered.positions4029 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40085@RTC40085.202449969».rule.agrees⟩

namespace «CA:40091@RTC40091.1974991»
def site := TaxLaw.StatutoryCases.«CA:40091@RTC40091.1974991»
theorem version : site.anchor = { key := "CA:40091@RTC40091.1974991", digest := "35dd863ab05008d61768f3f8cfc832c51211ad2d0856e059135edaf1d556be73" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 3, role := TaxLaw.CheckCalifornia.NoticeParty.electricUtility, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.PetitionDisposition.rightToPetition 132 false false)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40091@RTC40091.1974991»
theorem «CA:40091@RTC40091.1974991» : Checked TaxLaw.StatutoryCases.«CA:40091@RTC40091.1974991» Registered.positions4030 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40091@RTC40091.1974991».rule.agrees⟩

namespace «CA:40092@RTC40092.1974991»
def site := TaxLaw.StatutoryCases.«CA:40092@RTC40092.1974991»
theorem version : site.anchor = { key := "CA:40092@RTC40092.1974991", digest := "2a466ef3ad07c8a8c2911e39bb975732a000d04d8b9a705bf20f834e383d2295" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, kind := TaxLaw.CheckCalifornia.RequestKind.redetermination, written := true, specificGrounds := true, daysUntilOrderOrDecision := some 1 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { writingAndSpecificGroundsPresent := true, mayAmendToAddGrounds := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40092@RTC40092.1974991»
theorem «CA:40092@RTC40092.1974991» : Checked TaxLaw.StatutoryCases.«CA:40092@RTC40092.1974991» Registered.positions4031 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40092@RTC40092.1974991».rule.agrees⟩

namespace «CA:40093@RTC40093.1974991»
def site := TaxLaw.StatutoryCases.«CA:40093@RTC40093.1974991»
theorem version : site.anchor = { key := "CA:40093@RTC40093.1974991", digest := "775733bbe424292351a6c9f4a0a2247b570b5cccc5a14256ab896949ee16cd50" } := rfl
def input : site.rule.Facts := { request := { account := TaxLaw.CheckCalifornia.Account.energy, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 3, role := TaxLaw.CheckCalifornia.NoticeParty.electricUtility, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }, noticeIssuedDay := 100, filedDay := 132, oralHearingRequestedInPetition := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustReconsider := true, grantOralHearingWithTimeAndPlaceNoticeDays := some 10, evidenceAndArgumentBeforeBoardOrRepresentative := false, notifyCommissionerToo := false, expresslyWritten := false, noticeMethodUnderRTC := none, mayContinueIfNecessary := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40093@RTC40093.1974991»
theorem «CA:40093@RTC40093.1974991» : Checked TaxLaw.StatutoryCases.«CA:40093@RTC40093.1974991» Registered.positions4032 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40093@RTC40093.1974991».rule.agrees⟩

namespace «CA:40095@RTC40095.1974991»
def site := TaxLaw.StatutoryCases.«CA:40095@RTC40095.1974991»
theorem version : site.anchor = { key := "CA:40095@RTC40095.1974991", digest := "040a8588045a7ab09f7933286b1114769e5f77c4311f79a10f3581c9e9ff266c" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, orderOrDecisionOnRedetermination := true, insuranceDeficiencyAssessment := false, addressedToPetitioner := true, recipient := TaxLaw.CheckCalifornia.NoticeParty.electricUtility, notice := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 100 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { statutoryFinalityDay := 130, thisSectionMakesResultingAssessmentPayableThen := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40095@RTC40095.1974991»
theorem «CA:40095@RTC40095.1974991» : Checked TaxLaw.StatutoryCases.«CA:40095@RTC40095.1974991» Registered.positions4034 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40095@RTC40095.1974991».rule.agrees⟩

namespace «CA:40096@RTC40096.1993589163»
def site := TaxLaw.StatutoryCases.«CA:40096@RTC40096.1993589163»
theorem version : site.anchor = { key := "CA:40096@RTC40096.1993589163", digest := "3a4405c267d634c47743717e90c628fdaedf04e2f148fabe1f570f21b8e79436" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 3, finalDay := 130, consecutiveHolidaysStartingOnFinalDay := 2, principalCents := 50000, paidOrCreditedToPrincipal := [(132, 20000), (133, 30000)], asOfEndOfDay := 140 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { determinationDueInFullOnFinalityDay := 130, lastTimelyPaymentDay := 132, addedPenaltyTenthsOfCent := 30000, remittanceAndCopy := TaxLaw.CheckCalifornia.NoticeRemittance.noAdditionalDirectionHere }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40096@RTC40096.1993589163»
theorem «CA:40096@RTC40096.1993589163» : Checked TaxLaw.StatutoryCases.«CA:40096@RTC40096.1993589163» Registered.positions4035 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40096@RTC40096.1993589163».rule.agrees⟩

namespace «CA:40097@RTC40097.202449970»
def site := TaxLaw.StatutoryCases.«CA:40097@RTC40097.202449970»
theorem version : site.anchor = { key := "CA:40097@RTC40097.202449970", digest := "b8dd11af6a7a5f19225bf9d8264a1641a5de14cd8a4b24aecf6f0f1bbd70965c" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.redeterminationArticle, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40097@RTC40097.202449970»
theorem «CA:40097@RTC40097.202449970» : Checked TaxLaw.StatutoryCases.«CA:40097@RTC40097.202449970» Registered.positions4036 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40097@RTC40097.202449970».rule.agrees⟩

namespace «CA:40113@RTC40113.1974991»
def site := TaxLaw.StatutoryCases.«CA:40113@RTC40113.1974991»
theorem version : site.anchor = { key := "CA:40113@RTC40113.1974991", digest := "6891cbeeaf8bd0ef1737864a10d6d8d939d0a13cdb1a2bd6dc66ca7c51efd9de" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, kind := TaxLaw.CheckCalifornia.RequestKind.taxRefund, inWriting := true, identifiesSpecificGrounds := true, signature := TaxLaw.CheckCalifornia.Signature.claimant, classMembers := [] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ClaimForm.meetsThisSectionsForm)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40113@RTC40113.1974991»
theorem «CA:40113@RTC40113.1974991» : Checked TaxLaw.StatutoryCases.«CA:40113@RTC40113.1974991» Registered.positions4061 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40113@RTC40113.1974991».rule.agrees⟩

namespace «CA:40117@RTC40117.19984208»
def site := TaxLaw.StatutoryCases.«CA:40117@RTC40117.19984208»
theorem version : site.anchor = { key := "CA:40117@RTC40117.19984208", digest := "9aecfa6a9348ba847832ee5499cfd1de34370a600232d71a250b6741b20cd56d" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, overpaidCents := 2100, insurerOrSurplusLineBroker := true, agencyFoundIntentional := false, agencyFoundCareless := false, agencyFoundOutsideBonaFideOrderlyDischargeOfReasonablySupposedLiability := false, filedRefundClaim := true, claimantRequestedDeferral := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { allInterestOnOverpaymentForbidden := false, mayConditionDeferralOnWaiverLimitedToRequestedPeriod := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40117@RTC40117.19984208»
theorem «CA:40117@RTC40117.19984208» : Checked TaxLaw.StatutoryCases.«CA:40117@RTC40117.19984208» Registered.positions4065 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40117@RTC40117.19984208».rule.agrees⟩

namespace «CA:40125@RTC40125.1974991»
def site := TaxLaw.StatutoryCases.«CA:40125@RTC40125.1974991»
theorem version : site.anchor = { key := "CA:40125@RTC40125.1974991", digest := "3485d4d77cd134ceed73f1bedd6e1d4a902f077c8fb4da867f2bf059e815cb46" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, defendant := TaxLaw.CheckCalifornia.ProcessDefendant.state, conduct := TaxLaw.CheckCalifornia.Restraint.collectSurcharge, agencyDeterminedTax := true, collectingPropertyTaxInBankruptcy := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { thisSectionForbidsIssuingRestraint := true, countyMayRequestReasonableAttorneyFees := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40125@RTC40125.1974991»
theorem «CA:40125@RTC40125.1974991» : Checked TaxLaw.StatutoryCases.«CA:40125@RTC40125.1974991» Registered.positions4067 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40125@RTC40125.1974991».rule.agrees⟩

namespace «CA:40129@RTC40129.1974991»
def site := TaxLaw.StatutoryCases.«CA:40129@RTC40129.1974991»
theorem version : site.anchor = { key := "CA:40129@RTC40129.1974991", digest := "d216aa7ab1d1e7f542de755f9e1450716288a3b3f4a8e392b3dcf8f46437b525" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, judgmentForPlaintiff := true, judgmentAgainstFTB := false, rtcCauseOfAction := 0, awardedCents := 10000, status := TaxLaw.CheckCalifornia.TaxpayerStatus.normal, balances := [{ account := TaxLaw.CheckCalifornia.Account.energy, category := TaxLaw.CheckCalifornia.DebtKind.surcharge, dueCents := 2000, payable := true }, { account := TaxLaw.CheckCalifornia.Account.energy, category := TaxLaw.CheckCalifornia.DebtKind.interest, dueCents := 200, payable := true }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { creditFirstCents := 2000, refundBalanceCents := 8000, refundTo := TaxLaw.CheckCalifornia.TaxRecipient.plaintiff, thisSectionRequiresTreasurerOnControllerWarrant := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40129@RTC40129.1974991»
theorem «CA:40129@RTC40129.1974991» : Checked TaxLaw.StatutoryCases.«CA:40129@RTC40129.1974991» Registered.positions4071 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40129@RTC40129.1974991».rule.agrees⟩

namespace «CA:40131@RTC40131.1974991»
def site := TaxLaw.StatutoryCases.«CA:40131@RTC40131.1974991»
theorem version : site.anchor = { key := "CA:40131@RTC40131.1974991", digest := "3818d3276189ca6a6085dc3c8a216e50c614142491829adbb95f4eb1ba0448a9" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, defendant := TaxLaw.CheckCalifornia.DefendantAuthority.taxAgency, recoveryOfPaidItem := some (TaxLaw.CheckCalifornia.PaidItem.tax), rtcCauseOfAction := 0, payerId := 1, broughtById := 2, inNameOfId := 2, assignments := [{ assigneeId := 2, acquiredUnderlyingBusiness := false, succeededToInterestByAcquisition := false }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { assigneeBar := true, separateOtherPayerBar := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40131@RTC40131.1974991»
theorem «CA:40131@RTC40131.1974991» : Checked TaxLaw.StatutoryCases.«CA:40131@RTC40131.1974991» Registered.positions4073 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40131@RTC40131.1974991».rule.agrees⟩

namespace «CA:40136@RTC40136.199860931»
def site := TaxLaw.StatutoryCases.«CA:40136@RTC40136.199860931»
theorem version : site.anchor = { key := "CA:40136@RTC40136.199860931", digest := "dda3c14efc5f4832cdb1c48cdc79dfe7f1abe0686af438ec5414f83a2eae0d44" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.CourtEffect.courtMayOrderVenueChange)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40136@RTC40136.199860931»
theorem «CA:40136@RTC40136.199860931» : Checked TaxLaw.StatutoryCases.«CA:40136@RTC40136.199860931» Registered.positions4075 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40136@RTC40136.199860931».rule.agrees⟩

namespace «CA:40137@RTC40137.199860931»
def site := TaxLaw.StatutoryCases.«CA:40137@RTC40137.199860931»
theorem version : site.anchor = { key := "CA:40137@RTC40137.199860931", digest := "dfd34ae10ff0b0b4b5bd93540f110281d8cfa147407a493ba80afad644084742" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralMustProsecuteCivilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40137@RTC40137.199860931»
theorem «CA:40137@RTC40137.199860931» : Checked TaxLaw.StatutoryCases.«CA:40137@RTC40137.199860931» Registered.positions4076 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40137@RTC40137.199860931».rule.agrees⟩

namespace «CA:40142@RTC40142.1974991»
def site := TaxLaw.StatutoryCases.«CA:40142@RTC40142.1974991»
theorem version : site.anchor = { key := "CA:40142@RTC40142.1974991", digest := "987c896550696da3f0722a529739a9f8204e5f37e7fd1a8d12f7f6e33c5f554b" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.collectDelinquency, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralMustProsecuteCivilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40142@RTC40142.1974991»
theorem «CA:40142@RTC40142.1974991» : Checked TaxLaw.StatutoryCases.«CA:40142@RTC40142.1974991» Registered.positions4078 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40142@RTC40142.1974991».rule.agrees⟩

namespace «CA:40143@RTC40143.1974991»
def site := TaxLaw.StatutoryCases.«CA:40143@RTC40143.1974991»
theorem version : site.anchor = { key := "CA:40143@RTC40143.1974991", digest := "bdfb212544441a8fb5c9d631167be155fda787a1b72e240e5bc85fa37e5942f6" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.collectDelinquency, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.mayAttachWithoutPriorBondOrAffidavit)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40143@RTC40143.1974991»
theorem «CA:40143@RTC40143.1974991» : Checked TaxLaw.StatutoryCases.«CA:40143@RTC40143.1974991» Registered.positions4079 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40143@RTC40143.1974991».rule.agrees⟩

namespace «CA:40166@RTC40166.1996100310»
def site := TaxLaw.StatutoryCases.«CA:40166@RTC40166.1996100310»
theorem version : site.anchor = { key := "CA:40166@RTC40166.1996100310", digest := "c284a2e094cc607fb1473a92536a65f2c6cc7bed852481c5ad9fb9e73c03bb98" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, debtorIsPartnership := true, writtenAgreement := true, titleToAllBusinessAssetsInPartnershipNameRequired := true, applicantFurnishedToAgencyAt := TaxLaw.CheckCalifornia.FurnishedAt.sellerPermitApplication }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.FirmProtection.preserveCorporations16307cAndD)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40166@RTC40166.1996100310»
theorem «CA:40166@RTC40166.1996100310» : Checked TaxLaw.StatutoryCases.«CA:40166@RTC40166.1996100310» Registered.positions4093 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40166@RTC40166.1996100310».rule.agrees⟩

namespace «CA:40177.1@RTC40177.1.201410522»
def site := TaxLaw.StatutoryCases.«CA:40177.1@RTC40177.1.201410522»
theorem version : site.anchor = { key := "CA:40177.1@RTC40177.1.201410522", digest := "040aaa90be690731dc25c8f82c424f5694587540c5314349a8b95df4cc9c1f3a" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, role := TaxLaw.CheckCalifornia.AuditActor.utility, charge := TaxLaw.CheckCalifornia.AuditCharge.utilitySubjectToPart, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40177.1@RTC40177.1.201410522»
theorem «CA:40177.1@RTC40177.1.201410522» : Checked TaxLaw.StatutoryCases.«CA:40177.1@RTC40177.1.201410522» Registered.positions4104 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40177.1@RTC40177.1.201410522».rule.agrees⟩

namespace «CA:40177.2@RTC40177.2.201410523»
def site := TaxLaw.StatutoryCases.«CA:40177.2@RTC40177.2.201410523»
theorem version : site.anchor = { key := "CA:40177.2@RTC40177.2.201410523", digest := "205a4d4cb595546f47bec31c1217458ae1708668d24b64dc4a242f9d4b7c33bd" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, role := TaxLaw.CheckCalifornia.AuditActor.utility, selectedByAgency := true, additionalCriteriaImposed := false, agencyIdentified := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactions, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionSchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], examinedForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.records, TaxLaw.CheckCalifornia.AuditMaterial.meters, TaxLaw.CheckCalifornia.AuditMaterial.equipment], madeAvailableForVerification := [TaxLaw.CheckCalifornia.AuditMaterial.computations] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { agencyMustIdentify := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactions, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionSchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], participantMustReviewForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.records, TaxLaw.CheckCalifornia.AuditMaterial.meters, TaxLaw.CheckCalifornia.AuditMaterial.equipment], participantMustMakeAvailable := [TaxLaw.CheckCalifornia.AuditMaterial.computations, TaxLaw.CheckCalifornia.AuditMaterial.records, TaxLaw.CheckCalifornia.AuditMaterial.meters, TaxLaw.CheckCalifornia.AuditMaterial.equipment], agencyRequirementsIdentified := true, examinationComplete := true, disclosureComplete := false, sameInformationRequiredInOtherAudits := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40177.2@RTC40177.2.201410523»
theorem «CA:40177.2@RTC40177.2.201410523» : Checked TaxLaw.StatutoryCases.«CA:40177.2@RTC40177.2.201410523» Registered.positions4105 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40177.2@RTC40177.2.201410523».rule.agrees⟩

namespace «CA:40177.3@RTC40177.3.201410524»
def site := TaxLaw.StatutoryCases.«CA:40177.3@RTC40177.3.201410524»
theorem version : site.anchor = { key := "CA:40177.3@RTC40177.3.201410524", digest := "d5347176409bd301e18f96c81d8d1d70605d601e1ef2410440509b5f28df20b0" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, role := TaxLaw.CheckCalifornia.AuditActor.utility, assertedPowerUnderRTC := 40174, requested := TaxLaw.CheckCalifornia.AuditMaterial.records }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ReservedPower.managedAuditDoesNotLimitExamination 40174)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40177.3@RTC40177.3.201410524»
theorem «CA:40177.3@RTC40177.3.201410524» : Checked TaxLaw.StatutoryCases.«CA:40177.3@RTC40177.3.201410524» Registered.positions4106 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40177.3@RTC40177.3.201410524».rule.agrees⟩

namespace «CA:40177.4@RTC40177.4.201410525»
def site := TaxLaw.StatutoryCases.«CA:40177.4@RTC40177.4.201410525»
theorem version : site.anchor = { key := "CA:40177.4@RTC40177.4.201410525", digest := "b380fc88d977f4f8dfd67212b470d900de5e50d93f49cdce2b835ccf16b6b779" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, role := TaxLaw.CheckCalifornia.AuditActor.utility, beganManagedAudit := true, completed := true, verifiedByAgency := true, agreementVoidedByAgency := false, failedRequirementNumbers := [], periodStart := 1, periodEnd := 90, liabilityDay := 90, unpaidCents := 10000, ordinaryAnnualBasisPoints := 900, instructedPaymentStart := 95, instructedPaymentEnd := 105 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { reducedRateHalfBasisPoints := some 900, mustPayLiabilityAndInterestWithin := some (95, 105), agencyMayResumeExaminationUnderLaw := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40177.4@RTC40177.4.201410525»
theorem «CA:40177.4@RTC40177.4.201410525» : Checked TaxLaw.StatutoryCases.«CA:40177.4@RTC40177.4.201410525» Registered.positions4107 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40177.4@RTC40177.4.201410525».rule.agrees⟩

namespace «CA:40177@RTC40177.201410521»
def site := TaxLaw.StatutoryCases.«CA:40177@RTC40177.201410521»
theorem version : site.anchor = { key := "CA:40177@RTC40177.201410521", digest := "b0142a0dac9bbd5b314f52c828eaece395135c94c5bec4c77cbd8c6953a5787b" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.energy, role := TaxLaw.CheckCalifornia.AuditActor.utility, charge := TaxLaw.CheckCalifornia.AuditCharge.utilitySubjectToPart, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:40177@RTC40177.201410521»
theorem «CA:40177@RTC40177.201410521» : Checked TaxLaw.StatutoryCases.«CA:40177@RTC40177.201410521» Registered.positions4108 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:40177@RTC40177.201410521».rule.agrees⟩

namespace «CA:41001@RTC41001.1976443»
def site := TaxLaw.StatutoryCases.«CA:41001@RTC41001.1976443»
theorem version : site.anchor = { key := "CA:41001@RTC41001.1976443", digest := "2e99a6e3cebd6dee9f30e7d5b30fdd10adae48f0a9675c72eac6896390d7bc70" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 20", designation := "Emergency Telephone Users Surcharge Act" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41001@RTC41001.1976443»
theorem «CA:41001@RTC41001.1976443» : Checked TaxLaw.StatutoryCases.«CA:41001@RTC41001.1976443» Registered.positions4154 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41001@RTC41001.1976443».rule.agrees⟩

namespace «CA:41061@RTC41061.202143275»
def site := TaxLaw.StatutoryCases.«CA:41061@RTC41061.202143275»
theorem version : site.anchor = { key := "CA:41061@RTC41061.202143275", digest := "665ed87525e2fb3a5c2f04f1a7d5a410d9ac8af554d0268423a7d0caf2d1c023" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, penaltySection := "41060", penaltySubdivision := "e", reliefSought := true, filedFactualStatementUnderPenaltyOfPerjury := true, agencyFoundReasonableCause := true, agencyFoundCircumstancesBeyondControl := true, agencyFoundOrdinaryCare := true, agencyFoundAbsenceOfWillfulNeglect := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustRelieveOnAgencyFindings := true, swornFactualStatementStillDueUnderThisSection := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41061@RTC41061.202143275»
theorem «CA:41061@RTC41061.202143275» : Checked TaxLaw.StatutoryCases.«CA:41061@RTC41061.202143275» Registered.positions4209 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41061@RTC41061.202143275».rule.agrees⟩

namespace «CA:41073@RTC41073.202143280»
def site := TaxLaw.StatutoryCases.«CA:41073@RTC41073.202143280»
theorem version : site.anchor = { key := "CA:41073@RTC41073.202143280", digest := "fe293ae12db522b686ae90bf9b2e97d57335b8c941f8893d98d388dcdab495cf" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, determinationOrAssessmentMade := true, commissionerProposalSection := none, deficiencyComponentsCents := [(1, { negligentOrNeglectful := true, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }), (9999, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false })], firstSalesAudit := false, evidenceExcludesGoodFaithReasonableReportingBelief := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { hundredthsOfCent := 100000, expresslyCumulative := false, regulation1703GenerallyOmitOnFirstAudit := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41073@RTC41073.202143280»
theorem «CA:41073@RTC41073.202143280» : Checked TaxLaw.StatutoryCases.«CA:41073@RTC41073.202143280» Registered.positions4216 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41073@RTC41073.202143280».rule.agrees⟩

namespace «CA:41074@RTC41074.202143281»
def site := TaxLaw.StatutoryCases.«CA:41074@RTC41074.202143281»
theorem version : site.anchor = { key := "CA:41074@RTC41074.202143281", digest := "7b71dd652e87e0b947e0d319a07a4dd2fcab6b839f70b34ed028b578942ca3c8" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, determinationOrAssessmentMade := true, commissionerProposalSection := none, deficiencyComponentsCents := [(1, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := true, intentToDefraud := true, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }), (9999, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false })], firstSalesAudit := false, evidenceExcludesGoodFaithReasonableReportingBelief := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { hundredthsOfCent := 250000, expresslyCumulative := false, regulation1703GenerallyOmitOnFirstAudit := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41074@RTC41074.202143281»
theorem «CA:41074@RTC41074.202143281» : Checked TaxLaw.StatutoryCases.«CA:41074@RTC41074.202143281» Registered.positions4217 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41074@RTC41074.202143281».rule.agrees⟩

namespace «CA:41075@RTC41075.202449971»
def site := TaxLaw.StatutoryCases.«CA:41075@RTC41075.202449971»
theorem version : site.anchor = { key := "CA:41075@RTC41075.202449971", digest := "5973943d453bad5876f0a9700ebc604acf7a14908384f88fd39f8d247e4eb129" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.deficiency, recipient := TaxLaw.CheckCalifornia.NoticeParty.serviceSupplier, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [TaxLaw.CheckCalifornia.ServiceComponent.determination], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41075@RTC41075.202449971»
theorem «CA:41075@RTC41075.202449971» : Checked TaxLaw.StatutoryCases.«CA:41075@RTC41075.202449971» Registered.positions4218 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41075@RTC41075.202449971».rule.agrees⟩

namespace «CA:41083@RTC41083.202143286»
def site := TaxLaw.StatutoryCases.«CA:41083@RTC41083.202143286»
theorem version : site.anchor = { key := "CA:41083@RTC41083.202143286", digest := "35562de680df7d7ac95cff9581c68e196dd1598621f6640bcaf092756a780012" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, party := TaxLaw.CheckCalifornia.OmissionParty.other, requiredReturnOrReport := TaxLaw.CheckCalifornia.FilingStatus.neglectedOrRefused, cause := { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := true, intentToDefraud := true, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }, assessedTaxOrFeeCents := 10001, otherNonPenaltyAmountRequiredCents := 0 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { additionalHundredthsOfCent := 250025, cumulativeWithBasePenaltyUnderRTC := 41080 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41083@RTC41083.202143286»
theorem «CA:41083@RTC41083.202143286» : Checked TaxLaw.StatutoryCases.«CA:41083@RTC41083.202143286» Registered.positions4227 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41083@RTC41083.202143286».rule.agrees⟩

namespace «CA:41084@RTC41084.202449975»
def site := TaxLaw.StatutoryCases.«CA:41084@RTC41084.202449975»
theorem version : site.anchor = { key := "CA:41084@RTC41084.202449975", digest := "0a4aecc683f315ca8c6cc6820acc3b669b374b7918d65bd595413a72e37aea82" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.nonfilingEstimate, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [TaxLaw.CheckCalifornia.ServiceComponent.estimate, TaxLaw.CheckCalifornia.ServiceComponent.determination, TaxLaw.CheckCalifornia.ServiceComponent.penalty], servePromptlyAfterDetermination := true, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41084@RTC41084.202449975»
theorem «CA:41084@RTC41084.202449975» : Checked TaxLaw.StatutoryCases.«CA:41084@RTC41084.202449975» Registered.positions4228 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41084@RTC41084.202449975».rule.agrees⟩

namespace «CA:41085@RTC41085.1976443»
def site := TaxLaw.StatutoryCases.«CA:41085@RTC41085.1976443»
theorem version : site.anchor = { key := "CA:41085@RTC41085.1976443", digest := "ab589de9bcc53abb1fc009d90065b92dfe567e467a1f51058bd60a36f82ebcea" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 3, role := TaxLaw.CheckCalifornia.NoticeParty.serviceSupplier, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.PetitionDisposition.rightToPetition 132 false false)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41085@RTC41085.1976443»
theorem «CA:41085@RTC41085.1976443» : Checked TaxLaw.StatutoryCases.«CA:41085@RTC41085.1976443» Registered.positions4229 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41085@RTC41085.1976443».rule.agrees⟩

namespace «CA:41086@RTC41086.202143288»
def site := TaxLaw.StatutoryCases.«CA:41086@RTC41086.202143288»
theorem version : site.anchor = { key := "CA:41086@RTC41086.202143288", digest := "72bf15c9f84f514d38537de377fcbb531599d123918dca15f940fd7b25a5787c" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, kind := TaxLaw.CheckCalifornia.RequestKind.redetermination, written := true, specificGrounds := true, daysUntilOrderOrDecision := some 1 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { writingAndSpecificGroundsPresent := true, mayAmendToAddGrounds := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41086@RTC41086.202143288»
theorem «CA:41086@RTC41086.202143288» : Checked TaxLaw.StatutoryCases.«CA:41086@RTC41086.202143288» Registered.positions4230 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41086@RTC41086.202143288».rule.agrees⟩

namespace «CA:41087@RTC41087.202143289»
def site := TaxLaw.StatutoryCases.«CA:41087@RTC41087.202143289»
theorem version : site.anchor = { key := "CA:41087@RTC41087.202143289", digest := "1b13390c943ff59ae44195abbc7745b361eaab2ccb7975d9e0a28dfbef530248" } := rfl
def input : site.rule.Facts := { request := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 3, role := TaxLaw.CheckCalifornia.NoticeParty.serviceSupplier, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }, noticeIssuedDay := 100, filedDay := 132, oralHearingRequestedInPetition := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustReconsider := true, grantOralHearingWithTimeAndPlaceNoticeDays := some 10, evidenceAndArgumentBeforeBoardOrRepresentative := false, notifyCommissionerToo := false, expresslyWritten := true, noticeMethodUnderRTC := none, mayContinueIfNecessary := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41087@RTC41087.202143289»
theorem «CA:41087@RTC41087.202143289» : Checked TaxLaw.StatutoryCases.«CA:41087@RTC41087.202143289» Registered.positions4231 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41087@RTC41087.202143289».rule.agrees⟩

namespace «CA:41089@RTC41089.202143291»
def site := TaxLaw.StatutoryCases.«CA:41089@RTC41089.202143291»
theorem version : site.anchor = { key := "CA:41089@RTC41089.202143291", digest := "ab1d8fe13b778d4b392918f4ef5a0049581a13ce9cb40c742c9cc321fbf3bc94" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, orderOrDecisionOnRedetermination := true, insuranceDeficiencyAssessment := false, addressedToPetitioner := true, recipient := TaxLaw.CheckCalifornia.NoticeParty.serviceSupplier, notice := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 100 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { statutoryFinalityDay := 130, thisSectionMakesResultingAssessmentPayableThen := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41089@RTC41089.202143291»
theorem «CA:41089@RTC41089.202143291» : Checked TaxLaw.StatutoryCases.«CA:41089@RTC41089.202143291» Registered.positions4233 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41089@RTC41089.202143291».rule.agrees⟩

namespace «CA:41090@RTC41090.202143292»
def site := TaxLaw.StatutoryCases.«CA:41090@RTC41090.202143292»
theorem version : site.anchor = { key := "CA:41090@RTC41090.202143292", digest := "4bee2a2e4062c193cdf48e0b79c9430628d2d19cfe859ea5adfc12ce7d6785b6" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 3, finalDay := 130, consecutiveHolidaysStartingOnFinalDay := 2, principalCents := 50000, paidOrCreditedToPrincipal := [(132, 20000), (133, 30000)], asOfEndOfDay := 140 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { determinationDueInFullOnFinalityDay := 130, lastTimelyPaymentDay := 132, addedPenaltyTenthsOfCent := 30000, remittanceAndCopy := TaxLaw.CheckCalifornia.NoticeRemittance.noAdditionalDirectionHere }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41090@RTC41090.202143292»
theorem «CA:41090@RTC41090.202143292» : Checked TaxLaw.StatutoryCases.«CA:41090@RTC41090.202143292» Registered.positions4236 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41090@RTC41090.202143292».rule.agrees⟩

namespace «CA:41091@RTC41091.202449976»
def site := TaxLaw.StatutoryCases.«CA:41091@RTC41091.202449976»
theorem version : site.anchor = { key := "CA:41091@RTC41091.202449976", digest := "e6be0da9bd3efef90479e0cf91c6a816c0e62eafde297b0cadc7c7c7a2623269" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.redeterminationArticle, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41091@RTC41091.202449976»
theorem «CA:41091@RTC41091.202449976» : Checked TaxLaw.StatutoryCases.«CA:41091@RTC41091.202449976» Registered.positions4237 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41091@RTC41091.202449976».rule.agrees⟩

namespace «CA:41102@RTC41102.1976443»
def site := TaxLaw.StatutoryCases.«CA:41102@RTC41102.1976443»
theorem version : site.anchor = { key := "CA:41102@RTC41102.1976443", digest := "5f6f56da98762f24266ed9cd2a252ef35377b0678c08ba815fd5ce2eb8627e1c" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, kind := TaxLaw.CheckCalifornia.RequestKind.taxRefund, inWriting := true, identifiesSpecificGrounds := true, signature := TaxLaw.CheckCalifornia.Signature.claimant, classMembers := [] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ClaimForm.meetsThisSectionsForm)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41102@RTC41102.1976443»
theorem «CA:41102@RTC41102.1976443» : Checked TaxLaw.StatutoryCases.«CA:41102@RTC41102.1976443» Registered.positions4252 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41102@RTC41102.1976443».rule.agrees⟩

namespace «CA:41106@RTC41106.2021432106»
def site := TaxLaw.StatutoryCases.«CA:41106@RTC41106.2021432106»
theorem version : site.anchor = { key := "CA:41106@RTC41106.2021432106", digest := "77cef3e04b8ab61b0060033e6f63ac2e9b9d7af71ecc080282e22f72f28f41f9" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, overpaidCents := 2100, insurerOrSurplusLineBroker := true, agencyFoundIntentional := false, agencyFoundCareless := false, agencyFoundOutsideBonaFideOrderlyDischargeOfReasonablySupposedLiability := false, filedRefundClaim := true, claimantRequestedDeferral := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { allInterestOnOverpaymentForbidden := false, mayConditionDeferralOnWaiverLimitedToRequestedPeriod := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41106@RTC41106.2021432106»
theorem «CA:41106@RTC41106.2021432106» : Checked TaxLaw.StatutoryCases.«CA:41106@RTC41106.2021432106» Registered.positions4256 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41106@RTC41106.2021432106».rule.agrees⟩

namespace «CA:41108@RTC41108.1976443»
def site := TaxLaw.StatutoryCases.«CA:41108@RTC41108.1976443»
theorem version : site.anchor = { key := "CA:41108@RTC41108.1976443", digest := "4a7f2bbbf5d2d44ea5ac092f4d080479a08e9e5ab3e0659882c65b3e0d502db2" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, defendant := TaxLaw.CheckCalifornia.ProcessDefendant.state, conduct := TaxLaw.CheckCalifornia.Restraint.collectTax, agencyDeterminedTax := true, collectingPropertyTaxInBankruptcy := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { thisSectionForbidsIssuingRestraint := true, countyMayRequestReasonableAttorneyFees := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41108@RTC41108.1976443»
theorem «CA:41108@RTC41108.1976443» : Checked TaxLaw.StatutoryCases.«CA:41108@RTC41108.1976443» Registered.positions4258 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41108@RTC41108.1976443».rule.agrees⟩

namespace «CA:41112@RTC41112.1976443»
def site := TaxLaw.StatutoryCases.«CA:41112@RTC41112.1976443»
theorem version : site.anchor = { key := "CA:41112@RTC41112.1976443", digest := "e8db25c2e0a472a77723831bc0c5c0fe96552d909b3c92ac90e1ed622f7da4ce" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, judgmentForPlaintiff := true, judgmentAgainstFTB := false, rtcCauseOfAction := 0, awardedCents := 10000, status := TaxLaw.CheckCalifornia.TaxpayerStatus.normal, balances := [{ account := TaxLaw.CheckCalifornia.Account.emergencyPhone, category := TaxLaw.CheckCalifornia.DebtKind.surcharge, dueCents := 2000, payable := true }, { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, category := TaxLaw.CheckCalifornia.DebtKind.interest, dueCents := 200, payable := true }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { creditFirstCents := 2000, refundBalanceCents := 8000, refundTo := TaxLaw.CheckCalifornia.TaxRecipient.plaintiff, thisSectionRequiresTreasurerOnControllerWarrant := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41112@RTC41112.1976443»
theorem «CA:41112@RTC41112.1976443» : Checked TaxLaw.StatutoryCases.«CA:41112@RTC41112.1976443» Registered.positions4263 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41112@RTC41112.1976443».rule.agrees⟩

namespace «CA:41114.2@RTC41114.2.199860933»
def site := TaxLaw.StatutoryCases.«CA:41114.2@RTC41114.2.199860933»
theorem version : site.anchor = { key := "CA:41114.2@RTC41114.2.199860933", digest := "2e2972abd38f4b7bb9aa1ee8980d1494fd09059e1b0172b92eba646c25394dbc" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.CourtEffect.courtMayOrderVenueChange)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41114.2@RTC41114.2.199860933»
theorem «CA:41114.2@RTC41114.2.199860933» : Checked TaxLaw.StatutoryCases.«CA:41114.2@RTC41114.2.199860933» Registered.positions4266 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41114.2@RTC41114.2.199860933».rule.agrees⟩

namespace «CA:41114.3@RTC41114.3.199860933»
def site := TaxLaw.StatutoryCases.«CA:41114.3@RTC41114.3.199860933»
theorem version : site.anchor = { key := "CA:41114.3@RTC41114.3.199860933", digest := "5f0fe5de456b44ec941224c37f2945030bb95806d3a001ca3926461576a5a6af" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralMustProsecuteCivilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41114.3@RTC41114.3.199860933»
theorem «CA:41114.3@RTC41114.3.199860933» : Checked TaxLaw.StatutoryCases.«CA:41114.3@RTC41114.3.199860933» Registered.positions4267 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41114.3@RTC41114.3.199860933».rule.agrees⟩

namespace «CA:41114@RTC41114.2021432111»
def site := TaxLaw.StatutoryCases.«CA:41114@RTC41114.2021432111»
theorem version : site.anchor = { key := "CA:41114@RTC41114.2021432111", digest := "1505a4ac04aa9b8b2912f6c1c3511e6ae8f79812463aafe0487e089096e4648a" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, defendant := TaxLaw.CheckCalifornia.DefendantAuthority.taxAgency, recoveryOfPaidItem := some (TaxLaw.CheckCalifornia.PaidItem.tax), rtcCauseOfAction := 0, payerId := 1, broughtById := 2, inNameOfId := 2, assignments := [{ assigneeId := 2, acquiredUnderlyingBusiness := false, succeededToInterestByAcquisition := false }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { assigneeBar := true, separateOtherPayerBar := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41114@RTC41114.2021432111»
theorem «CA:41114@RTC41114.2021432111» : Checked TaxLaw.StatutoryCases.«CA:41114@RTC41114.2021432111» Registered.positions4268 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41114@RTC41114.2021432111».rule.agrees⟩

namespace «CA:41116@RTC41116.1976443»
def site := TaxLaw.StatutoryCases.«CA:41116@RTC41116.1976443»
theorem version : site.anchor = { key := "CA:41116@RTC41116.1976443", digest := "4c7688847b8586ff83c15cf84698ad8d47eca7cd2f8cc449410edfdac9981016" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.collectDelinquency, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralMustProsecuteCivilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41116@RTC41116.1976443»
theorem «CA:41116@RTC41116.1976443» : Checked TaxLaw.StatutoryCases.«CA:41116@RTC41116.1976443» Registered.positions4270 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41116@RTC41116.1976443».rule.agrees⟩

namespace «CA:41117@RTC41117.1982517373»
def site := TaxLaw.StatutoryCases.«CA:41117@RTC41117.1982517373»
theorem version : site.anchor = { key := "CA:41117@RTC41117.1982517373", digest := "57e1aa48bbbd9979065d5889d402af73492d6dbe31cf5c06e4fa6fe96d73e7e8" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.collectDelinquency, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.mayAttachWithoutPriorAffidavit)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41117@RTC41117.1982517373»
theorem «CA:41117@RTC41117.1982517373» : Checked TaxLaw.StatutoryCases.«CA:41117@RTC41117.1982517373» Registered.positions4271 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41117@RTC41117.1982517373».rule.agrees⟩

namespace «CA:41127.5@RTC41127.5.2021432124»
def site := TaxLaw.StatutoryCases.«CA:41127.5@RTC41127.5.2021432124»
theorem version : site.anchor = { key := "CA:41127.5@RTC41127.5.2021432124", digest := "977a91dfe7f4e326169e16044b8310ad8d342949fc362512cd13a3af1a1e6953" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, debtorIsPartnership := true, writtenAgreement := true, titleToAllBusinessAssetsInPartnershipNameRequired := true, applicantFurnishedToAgencyAt := TaxLaw.CheckCalifornia.FurnishedAt.sellerPermitApplication }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.FirmProtection.preserveCorporations16307cAndD)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41127.5@RTC41127.5.2021432124»
theorem «CA:41127.5@RTC41127.5.2021432124» : Checked TaxLaw.StatutoryCases.«CA:41127.5@RTC41127.5.2021432124» Registered.positions4284 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41127.5@RTC41127.5.2021432124».rule.agrees⟩

namespace «CA:41133.1@RTC41133.1.2021432131»
def site := TaxLaw.StatutoryCases.«CA:41133.1@RTC41133.1.2021432131»
theorem version : site.anchor = { key := "CA:41133.1@RTC41133.1.2021432131", digest := "cf01339122b6cef8c5d6783b6fb74c746c06824291a8b25ba4d810bad109b1cb" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, role := TaxLaw.CheckCalifornia.AuditActor.serviceSupplier, charge := TaxLaw.CheckCalifornia.AuditCharge.paidEmergencySurcharge, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41133.1@RTC41133.1.2021432131»
theorem «CA:41133.1@RTC41133.1.2021432131» : Checked TaxLaw.StatutoryCases.«CA:41133.1@RTC41133.1.2021432131» Registered.positions4296 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41133.1@RTC41133.1.2021432131».rule.agrees⟩

namespace «CA:41133.2@RTC41133.2.2021432132»
def site := TaxLaw.StatutoryCases.«CA:41133.2@RTC41133.2.2021432132»
theorem version : site.anchor = { key := "CA:41133.2@RTC41133.2.2021432132", digest := "c14e0f53a7464d01312d72a8cce061e748797f2515ac88f160cbb22d27ee09ab" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, role := TaxLaw.CheckCalifornia.AuditActor.serviceSupplier, selectedByAgency := true, additionalCriteriaImposed := false, agencyIdentified := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactions, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionSchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], examinedForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.records, TaxLaw.CheckCalifornia.AuditMaterial.returns], madeAvailableForVerification := [TaxLaw.CheckCalifornia.AuditMaterial.computations] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { agencyMustIdentify := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactions, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionSchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], participantMustReviewForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.records, TaxLaw.CheckCalifornia.AuditMaterial.returns], participantMustMakeAvailable := [TaxLaw.CheckCalifornia.AuditMaterial.computations, TaxLaw.CheckCalifornia.AuditMaterial.records, TaxLaw.CheckCalifornia.AuditMaterial.returns], agencyRequirementsIdentified := true, examinationComplete := true, disclosureComplete := false, sameInformationRequiredInOtherAudits := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41133.2@RTC41133.2.2021432132»
theorem «CA:41133.2@RTC41133.2.2021432132» : Checked TaxLaw.StatutoryCases.«CA:41133.2@RTC41133.2.2021432132» Registered.positions4297 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41133.2@RTC41133.2.2021432132».rule.agrees⟩

namespace «CA:41133.3@RTC41133.3.2021432133»
def site := TaxLaw.StatutoryCases.«CA:41133.3@RTC41133.3.2021432133»
theorem version : site.anchor = { key := "CA:41133.3@RTC41133.3.2021432133", digest := "35a94474bb18f0f375e601c4028b89a57e5c99541a1914f795cfba823118b8fc" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, role := TaxLaw.CheckCalifornia.AuditActor.serviceSupplier, assertedPowerUnderRTC := 41130, requested := TaxLaw.CheckCalifornia.AuditMaterial.records }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.ReservedPower.managedAuditDoesNotLimitInspectionAndAudit 41130)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41133.3@RTC41133.3.2021432133»
theorem «CA:41133.3@RTC41133.3.2021432133» : Checked TaxLaw.StatutoryCases.«CA:41133.3@RTC41133.3.2021432133» Registered.positions4298 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41133.3@RTC41133.3.2021432133».rule.agrees⟩

namespace «CA:41133.4@RTC41133.4.2021432134»
def site := TaxLaw.StatutoryCases.«CA:41133.4@RTC41133.4.2021432134»
theorem version : site.anchor = { key := "CA:41133.4@RTC41133.4.2021432134", digest := "6abb9d09ed40c5c9b3b361bf6ef9fb55fe3fa1aea10a3724c42996547ce942ab" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, role := TaxLaw.CheckCalifornia.AuditActor.serviceSupplier, beganManagedAudit := true, completed := true, verifiedByAgency := true, agreementVoidedByAgency := false, failedRequirementNumbers := [], periodStart := 1, periodEnd := 90, liabilityDay := 90, unpaidCents := 10000, ordinaryAnnualBasisPoints := 900, instructedPaymentStart := 95, instructedPaymentEnd := 105 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { reducedRateHalfBasisPoints := some 900, mustPayLiabilityAndInterestWithin := some (95, 105), agencyMayResumeExaminationUnderLaw := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41133.4@RTC41133.4.2021432134»
theorem «CA:41133.4@RTC41133.4.2021432134» : Checked TaxLaw.StatutoryCases.«CA:41133.4@RTC41133.4.2021432134» Registered.positions4299 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41133.4@RTC41133.4.2021432134».rule.agrees⟩

namespace «CA:41133@RTC41133.2021432130»
def site := TaxLaw.StatutoryCases.«CA:41133@RTC41133.2021432130»
theorem version : site.anchor = { key := "CA:41133@RTC41133.2021432130", digest := "82283bca1c8768bf2729bdd3e67ab6266deb3cee775c60c0c6a1e2a14c33a858" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.emergencyPhone, role := TaxLaw.CheckCalifornia.AuditActor.serviceSupplier, charge := TaxLaw.CheckCalifornia.AuditCharge.paidEmergencySurcharge, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:41133@RTC41133.2021432130»
theorem «CA:41133@RTC41133.2021432130» : Checked TaxLaw.StatutoryCases.«CA:41133@RTC41133.2021432130» Registered.positions4300 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:41133@RTC41133.2021432130».rule.agrees⟩

namespace «CA:43001@RTC43001.19817563»
def site := TaxLaw.StatutoryCases.«CA:43001@RTC43001.19817563»
theorem version : site.anchor = { key := "CA:43001@RTC43001.19817563", digest := "db0ff3c13e7086d659af16655da26e6b9f1ec0b43e36b2142842db989b668f17" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 22", designation := "Hazardous Substances Tax Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43001@RTC43001.19817563»
theorem «CA:43001@RTC43001.19817563» : Checked TaxLaw.StatutoryCases.«CA:43001@RTC43001.19817563» Registered.positions4409 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43001@RTC43001.19817563».rule.agrees⟩

namespace «CA:43171@RTC43171.200092345»
def site := TaxLaw.StatutoryCases.«CA:43171@RTC43171.200092345»
theorem version : site.anchor = { key := "CA:43171@RTC43171.200092345", digest := "73e2a6e73b75c3a77db9654e6ac1308b3ce62c5a3febb5d19e9a7a502281e7af" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.hazardous, penaltySection := "43170", penaltySubdivision := "e", reliefSought := true, filedFactualStatementUnderPenaltyOfPerjury := true, agencyFoundReasonableCause := true, agencyFoundCircumstancesBeyondControl := true, agencyFoundOrdinaryCare := true, agencyFoundAbsenceOfWillfulNeglect := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustRelieveOnAgencyFindings := true, swornFactualStatementStillDueUnderThisSection := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43171@RTC43171.200092345»
theorem «CA:43171@RTC43171.200092345» : Checked TaxLaw.StatutoryCases.«CA:43171@RTC43171.200092345» Registered.positions4453 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43171@RTC43171.200092345».rule.agrees⟩

namespace «CA:43301@RTC43301.1984170712»
def site := TaxLaw.StatutoryCases.«CA:43301@RTC43301.1984170712»
theorem version : site.anchor = { key := "CA:43301@RTC43301.1984170712", digest := "1896926f525690190960e074ffa7731d345dfc9a9c32081da9d08f827d21e524" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.hazardous, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.other, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.PetitionDisposition.rightToPetition 132 false false)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43301@RTC43301.1984170712»
theorem «CA:43301@RTC43301.1984170712» : Checked TaxLaw.StatutoryCases.«CA:43301@RTC43301.1984170712» Registered.positions4463 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43301@RTC43301.1984170712».rule.agrees⟩

namespace «CA:43302@RTC43302.19817563»
def site := TaxLaw.StatutoryCases.«CA:43302@RTC43302.19817563»
theorem version : site.anchor = { key := "CA:43302@RTC43302.19817563", digest := "e06431a79bb8cd06a190d39a87206e15652a45b8074ff0eea530ad9d504b5de0" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.hazardous, kind := TaxLaw.CheckCalifornia.RequestKind.redetermination, written := true, specificGrounds := true, daysUntilOrderOrDecision := some 1 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { writingAndSpecificGroundsPresent := true, mayAmendToAddGrounds := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43302@RTC43302.19817563»
theorem «CA:43302@RTC43302.19817563» : Checked TaxLaw.StatutoryCases.«CA:43302@RTC43302.19817563» Registered.positions4464 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43302@RTC43302.19817563».rule.agrees⟩

namespace «CA:43303@RTC43303.1984170713»
def site := TaxLaw.StatutoryCases.«CA:43303@RTC43303.1984170713»
theorem version : site.anchor = { key := "CA:43303@RTC43303.1984170713", digest := "9be6493ee0c1f4b5125044e1fc4196fb3dd6a6a3e689a46ddec151506c970324" } := rfl
def input : site.rule.Facts := { request := { account := TaxLaw.CheckCalifornia.Account.hazardous, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.other, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }, noticeIssuedDay := 100, filedDay := 132, oralHearingRequestedInPetition := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustReconsider := true, grantOralHearingWithTimeAndPlaceNoticeDays := some 10, evidenceAndArgumentBeforeBoardOrRepresentative := false, notifyCommissionerToo := false, expresslyWritten := false, noticeMethodUnderRTC := none, mayContinueIfNecessary := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43303@RTC43303.1984170713»
theorem «CA:43303@RTC43303.1984170713» : Checked TaxLaw.StatutoryCases.«CA:43303@RTC43303.1984170713» Registered.positions4465 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43303@RTC43303.1984170713».rule.agrees⟩

namespace «CA:43305@RTC43305.19817563»
def site := TaxLaw.StatutoryCases.«CA:43305@RTC43305.19817563»
theorem version : site.anchor = { key := "CA:43305@RTC43305.19817563", digest := "f67203476fa80faaa5f0b5a34ab98970c830f1da74b42338c989a80fa602b395" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.hazardous, orderOrDecisionOnRedetermination := true, insuranceDeficiencyAssessment := false, addressedToPetitioner := true, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, notice := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 100 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { statutoryFinalityDay := 130, thisSectionMakesResultingAssessmentPayableThen := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43305@RTC43305.19817563»
theorem «CA:43305@RTC43305.19817563» : Checked TaxLaw.StatutoryCases.«CA:43305@RTC43305.19817563» Registered.positions4467 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43305@RTC43305.19817563».rule.agrees⟩

namespace «CA:43306@RTC43306.198249634»
def site := TaxLaw.StatutoryCases.«CA:43306@RTC43306.198249634»
theorem version : site.anchor = { key := "CA:43306@RTC43306.198249634", digest := "924b0530f74fc22d111e4547e9cb65835190dc0aa49ab52fdb7ac26cb63d0dd0" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.hazardous, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, finalDay := 130, consecutiveHolidaysStartingOnFinalDay := 2, principalCents := 50000, paidOrCreditedToPrincipal := [(132, 20000), (133, 30000)], asOfEndOfDay := 140 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { determinationDueInFullOnFinalityDay := 130, lastTimelyPaymentDay := 132, addedPenaltyTenthsOfCent := 30000, remittanceAndCopy := TaxLaw.CheckCalifornia.NoticeRemittance.noAdditionalDirectionHere }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43306@RTC43306.198249634»
theorem «CA:43306@RTC43306.198249634» : Checked TaxLaw.StatutoryCases.«CA:43306@RTC43306.198249634» Registered.positions4468 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43306@RTC43306.198249634».rule.agrees⟩

namespace «CA:43307@RTC43307.202449984»
def site := TaxLaw.StatutoryCases.«CA:43307@RTC43307.202449984»
theorem version : site.anchor = { key := "CA:43307@RTC43307.202449984", digest := "89b11661d3ff355f3aed2cf1465717d20ede177accb9160a82750c7d6bc1f5c7" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.hazardous, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.redeterminationArticle, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43307@RTC43307.202449984»
theorem «CA:43307@RTC43307.202449984» : Checked TaxLaw.StatutoryCases.«CA:43307@RTC43307.202449984» Registered.positions4469 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43307@RTC43307.202449984».rule.agrees⟩

namespace «CA:43447@RTC43447.1996100312»
def site := TaxLaw.StatutoryCases.«CA:43447@RTC43447.1996100312»
theorem version : site.anchor = { key := "CA:43447@RTC43447.1996100312", digest := "1646faea7f94d6f1c85890d42df8a7814910242bd8e4ef6e415544cddf3ba2bd" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.hazardous, debtorIsPartnership := true, writtenAgreement := true, titleToAllBusinessAssetsInPartnershipNameRequired := true, applicantFurnishedToAgencyAt := TaxLaw.CheckCalifornia.FurnishedAt.sellerPermitApplication }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.FirmProtection.preserveCorporations16307cAndD)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43447@RTC43447.1996100312»
theorem «CA:43447@RTC43447.1996100312» : Checked TaxLaw.StatutoryCases.«CA:43447@RTC43447.1996100312» Registered.positions4498 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43447@RTC43447.1996100312».rule.agrees⟩

namespace «CA:43456@RTC43456.199842010»
def site := TaxLaw.StatutoryCases.«CA:43456@RTC43456.199842010»
theorem version : site.anchor = { key := "CA:43456@RTC43456.199842010", digest := "d21d63ea0553b3f7a3cc3426716c2a2021b3a2cbfba97f89f6025deffcbcecf6" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.hazardous, overpaidCents := 2100, insurerOrSurplusLineBroker := true, agencyFoundIntentional := false, agencyFoundCareless := false, agencyFoundOutsideBonaFideOrderlyDischargeOfReasonablySupposedLiability := false, filedRefundClaim := true, claimantRequestedDeferral := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { allInterestOnOverpaymentForbidden := false, mayConditionDeferralOnWaiverLimitedToRequestedPeriod := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43456@RTC43456.199842010»
theorem «CA:43456@RTC43456.199842010» : Checked TaxLaw.StatutoryCases.«CA:43456@RTC43456.199842010» Registered.positions4512 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43456@RTC43456.199842010».rule.agrees⟩

namespace «CA:43471@RTC43471.19817563»
def site := TaxLaw.StatutoryCases.«CA:43471@RTC43471.19817563»
theorem version : site.anchor = { key := "CA:43471@RTC43471.19817563", digest := "8cd98d0f1e53bf450347dd06dca4a10098ba6e8666337c2c1ca380d7e08dfcd8" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.hazardous, defendant := TaxLaw.CheckCalifornia.ProcessDefendant.state, conduct := TaxLaw.CheckCalifornia.Restraint.collectTax, agencyDeterminedTax := true, collectingPropertyTaxInBankruptcy := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { thisSectionForbidsIssuingRestraint := true, countyMayRequestReasonableAttorneyFees := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43471@RTC43471.19817563»
theorem «CA:43471@RTC43471.19817563» : Checked TaxLaw.StatutoryCases.«CA:43471@RTC43471.19817563» Registered.positions4513 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43471@RTC43471.19817563».rule.agrees⟩

namespace «CA:43476@RTC43476.19817563»
def site := TaxLaw.StatutoryCases.«CA:43476@RTC43476.19817563»
theorem version : site.anchor = { key := "CA:43476@RTC43476.19817563", digest := "ead760f5d458aa9ad1338009aa6fdffd6ddc4c1f5aa9d934b43bd91f36169736" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.hazardous, judgmentForPlaintiff := true, judgmentAgainstFTB := false, rtcCauseOfAction := 0, awardedCents := 10000, status := TaxLaw.CheckCalifornia.TaxpayerStatus.normal, balances := [{ account := TaxLaw.CheckCalifornia.Account.hazardous, category := TaxLaw.CheckCalifornia.DebtKind.otherTax, dueCents := 2000, payable := true }, { account := TaxLaw.CheckCalifornia.Account.hazardous, category := TaxLaw.CheckCalifornia.DebtKind.interest, dueCents := 200, payable := true }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { creditFirstCents := 2000, refundBalanceCents := 8000, refundTo := TaxLaw.CheckCalifornia.TaxRecipient.plaintiff, thisSectionRequiresTreasurerOnControllerWarrant := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43476@RTC43476.19817563»
theorem «CA:43476@RTC43476.19817563» : Checked TaxLaw.StatutoryCases.«CA:43476@RTC43476.19817563» Registered.positions4518 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43476@RTC43476.19817563».rule.agrees⟩

namespace «CA:43478@RTC43478.198249640»
def site := TaxLaw.StatutoryCases.«CA:43478@RTC43478.198249640»
theorem version : site.anchor = { key := "CA:43478@RTC43478.198249640", digest := "a7ae2d1e2e353de33802ac44375b26d1ba1374ae49eb1f2fe8cc79d0fdc86f1d" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.hazardous, defendant := TaxLaw.CheckCalifornia.DefendantAuthority.taxAgency, recoveryOfPaidItem := some (TaxLaw.CheckCalifornia.PaidItem.tax), rtcCauseOfAction := 0, payerId := 1, broughtById := 2, inNameOfId := 2, assignments := [{ assigneeId := 2, acquiredUnderlyingBusiness := false, succeededToInterestByAcquisition := false }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { assigneeBar := true, separateOtherPayerBar := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43478@RTC43478.198249640»
theorem «CA:43478@RTC43478.198249640» : Checked TaxLaw.StatutoryCases.«CA:43478@RTC43478.198249640» Registered.positions4520 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43478@RTC43478.198249640».rule.agrees⟩

namespace «CA:43482@RTC43482.199860937»
def site := TaxLaw.StatutoryCases.«CA:43482@RTC43482.199860937»
theorem version : site.anchor = { key := "CA:43482@RTC43482.199860937", digest := "abb17b7c91160d66f584d64e3529ee2897fbecfff42f0f63520174f7a61f78b7" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.hazardous, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.CourtEffect.courtMayOrderVenueChange)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43482@RTC43482.199860937»
theorem «CA:43482@RTC43482.199860937» : Checked TaxLaw.StatutoryCases.«CA:43482@RTC43482.199860937» Registered.positions4522 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43482@RTC43482.199860937».rule.agrees⟩

namespace «CA:43483@RTC43483.199860938»
def site := TaxLaw.StatutoryCases.«CA:43483@RTC43483.199860938»
theorem version : site.anchor = { key := "CA:43483@RTC43483.199860938", digest := "3336842c2fc92cf7afd37739b546e13efa2eb05d7d68fb4784eff9622ba01b63" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.hazardous, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralMustProsecuteCivilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43483@RTC43483.199860938»
theorem «CA:43483@RTC43483.199860938» : Checked TaxLaw.StatutoryCases.«CA:43483@RTC43483.199860938» Registered.positions4523 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43483@RTC43483.199860938».rule.agrees⟩

namespace «CA:43504@RTC43504.19817563»
def site := TaxLaw.StatutoryCases.«CA:43504@RTC43504.19817563»
theorem version : site.anchor = { key := "CA:43504@RTC43504.19817563", digest := "b2df77b7f777fa89cbcee741459d30b86cb95d96116e0822e12e9427ad895f7b" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.hazardous, noticeRequiredInPart := true, partProvidesForMailOrService := true, specificMethodOtherwiseRequired := false, administrativeOrCourtProceeding := true, certifyingParty := TaxLaw.CheckCalifornia.Officer.agencyEmployee, methodStatedOnCertificate := TaxLaw.CheckCalifornia.Delivery.mail }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { primaFacieProofOfFactAndRegularity := true, mayMailOrServePersonallyLikeDeficiencyNotice := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43504@RTC43504.19817563»
theorem «CA:43504@RTC43504.19817563» : Checked TaxLaw.StatutoryCases.«CA:43504@RTC43504.19817563» Registered.positions4530 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43504@RTC43504.19817563».rule.agrees⟩

namespace «CA:43507.1@RTC43507.1.201410532»
def site := TaxLaw.StatutoryCases.«CA:43507.1@RTC43507.1.201410532»
theorem version : site.anchor = { key := "CA:43507.1@RTC43507.1.201410532", digest := "2350fb58c305728ca3e810fa2bdba7529d70faf8d736348c3324f06c61bd84fa" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.hazardous, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, charge := TaxLaw.CheckCalifornia.AuditCharge.taxedUnderPart, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43507.1@RTC43507.1.201410532»
theorem «CA:43507.1@RTC43507.1.201410532» : Checked TaxLaw.StatutoryCases.«CA:43507.1@RTC43507.1.201410532» Registered.positions4533 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43507.1@RTC43507.1.201410532».rule.agrees⟩

namespace «CA:43507.2@RTC43507.2.201410533»
def site := TaxLaw.StatutoryCases.«CA:43507.2@RTC43507.2.201410533»
theorem version : site.anchor = { key := "CA:43507.2@RTC43507.2.201410533", digest := "6c370d376efc56bb9ead9a682070b81e7a38225930f2f099dfd80b80b494df36" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.hazardous, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, selectedByAgency := true, additionalCriteriaImposed := false, agencyIdentified := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactionsOrActivities, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionOrActivitySchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], examinedForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], madeAvailableForVerification := [TaxLaw.CheckCalifornia.AuditMaterial.computations] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { agencyMustIdentify := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactionsOrActivities, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionOrActivitySchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], participantMustReviewForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], participantMustMakeAvailable := [TaxLaw.CheckCalifornia.AuditMaterial.computations, TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], agencyRequirementsIdentified := true, examinationComplete := true, disclosureComplete := false, sameInformationRequiredInOtherAudits := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43507.2@RTC43507.2.201410533»
theorem «CA:43507.2@RTC43507.2.201410533» : Checked TaxLaw.StatutoryCases.«CA:43507.2@RTC43507.2.201410533» Registered.positions4534 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43507.2@RTC43507.2.201410533».rule.agrees⟩

namespace «CA:43507.3@RTC43507.3.201410534»
def site := TaxLaw.StatutoryCases.«CA:43507.3@RTC43507.3.201410534»
theorem version : site.anchor = { key := "CA:43507.3@RTC43507.3.201410534", digest := "34df6dbb1a264f52c6cc830963758fb5472c0653bcf1fa84ceb8d842f56ba9db" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.hazardous, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, assertedPowerUnderRTC := 43502, requested := TaxLaw.CheckCalifornia.AuditMaterial.records }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ReservedPower.managedAuditDoesNotLimitExamination 43502)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43507.3@RTC43507.3.201410534»
theorem «CA:43507.3@RTC43507.3.201410534» : Checked TaxLaw.StatutoryCases.«CA:43507.3@RTC43507.3.201410534» Registered.positions4535 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43507.3@RTC43507.3.201410534».rule.agrees⟩

namespace «CA:43507.4@RTC43507.4.201410535»
def site := TaxLaw.StatutoryCases.«CA:43507.4@RTC43507.4.201410535»
theorem version : site.anchor = { key := "CA:43507.4@RTC43507.4.201410535", digest := "6c6551e21e7168c4a6f26f9d7fe22ac99609169ad73a633875e2fb6de0ec2d51" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.hazardous, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, beganManagedAudit := true, completed := true, verifiedByAgency := true, agreementVoidedByAgency := false, failedRequirementNumbers := [], periodStart := 1, periodEnd := 90, liabilityDay := 90, unpaidCents := 10000, ordinaryAnnualBasisPoints := 900, instructedPaymentStart := 95, instructedPaymentEnd := 105 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { reducedRateHalfBasisPoints := some 900, mustPayLiabilityAndInterestWithin := some (95, 105), agencyMayResumeExaminationUnderLaw := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43507.4@RTC43507.4.201410535»
theorem «CA:43507.4@RTC43507.4.201410535» : Checked TaxLaw.StatutoryCases.«CA:43507.4@RTC43507.4.201410535» Registered.positions4536 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43507.4@RTC43507.4.201410535».rule.agrees⟩

namespace «CA:43507@RTC43507.201410531»
def site := TaxLaw.StatutoryCases.«CA:43507@RTC43507.201410531»
theorem version : site.anchor = { key := "CA:43507@RTC43507.201410531", digest := "dda980b306fd035fdbe368779ddf536c1469d22ae6c51c6bb5acc53da0ef5a67" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.hazardous, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, charge := TaxLaw.CheckCalifornia.AuditCharge.taxedUnderPart, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43507@RTC43507.201410531»
theorem «CA:43507@RTC43507.201410531» : Checked TaxLaw.StatutoryCases.«CA:43507@RTC43507.201410531» Registered.positions4538 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43507@RTC43507.201410531».rule.agrees⟩

namespace «CA:43800@RTC43800.199412239»
def site := TaxLaw.StatutoryCases.«CA:43800@RTC43800.199412239»
theorem version : site.anchor = { key := "CA:43800@RTC43800.199412239", digest := "033b0393208e239c873f0a1249a7ce46d1feaff7b0986aabf77683795e167ae5" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 22.1", designation := "Hazardous Spill Prevention Fee Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:43800@RTC43800.199412239»
theorem «CA:43800@RTC43800.199412239» : Checked TaxLaw.StatutoryCases.«CA:43800@RTC43800.199412239» Registered.positions4581 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:43800@RTC43800.199412239».rule.agrees⟩

namespace «CA:44000@RTC44000.200349128»
def site := TaxLaw.StatutoryCases.«CA:44000@RTC44000.200349128»
theorem version : site.anchor = { key := "CA:44000@RTC44000.200349128", digest := "a28eb19322d9e91657ddea3eccded9fe89a72fd76e767cbfab78b2fee9f622a7" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 22.5", designation := "Marine Invasive Species Fee Collection Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:44000@RTC44000.200349128»
theorem «CA:44000@RTC44000.200349128» : Checked TaxLaw.StatutoryCases.«CA:44000@RTC44000.200349128» Registered.positions4596 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:44000@RTC44000.200349128».rule.agrees⟩

namespace «CA:45001@RTC45001.199365642»
def site := TaxLaw.StatutoryCases.«CA:45001@RTC45001.199365642»
theorem version : site.anchor = { key := "CA:45001@RTC45001.199365642", digest := "be79e6b2a0e8d02e52a08d856c91ebe0e9660d66ee7d303fdc29564d3f137758" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 23", designation := "Integrated Waste Management Fee Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45001@RTC45001.199365642»
theorem «CA:45001@RTC45001.199365642» : Checked TaxLaw.StatutoryCases.«CA:45001@RTC45001.199365642» Registered.positions4611 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45001@RTC45001.199365642».rule.agrees⟩

namespace «CA:45161@RTC45161.200092352»
def site := TaxLaw.StatutoryCases.«CA:45161@RTC45161.200092352»
theorem version : site.anchor = { key := "CA:45161@RTC45161.200092352", digest := "5b66b2ce837d98a4582a727514ee3f48abd3310fa62e7b6ee64b58c6d386bb5e" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.waste, penaltySection := "45160", penaltySubdivision := "e", reliefSought := true, filedFactualStatementUnderPenaltyOfPerjury := true, agencyFoundReasonableCause := true, agencyFoundCircumstancesBeyondControl := true, agencyFoundOrdinaryCare := true, agencyFoundAbsenceOfWillfulNeglect := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustRelieveOnAgencyFindings := true, swornFactualStatementStillDueUnderThisSection := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45161@RTC45161.200092352»
theorem «CA:45161@RTC45161.200092352» : Checked TaxLaw.StatutoryCases.«CA:45161@RTC45161.200092352» Registered.positions4642 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45161@RTC45161.200092352».rule.agrees⟩

namespace «CA:45301@RTC45301.198713196»
def site := TaxLaw.StatutoryCases.«CA:45301@RTC45301.198713196»
theorem version : site.anchor = { key := "CA:45301@RTC45301.198713196", digest := "fffeab0d2d6d3dc5b0c68a03b3492f03e8560e7b2c13b9638b82924aa1c98800" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.waste, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.other, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.PetitionDisposition.rightToPetition 132 false false)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45301@RTC45301.198713196»
theorem «CA:45301@RTC45301.198713196» : Checked TaxLaw.StatutoryCases.«CA:45301@RTC45301.198713196» Registered.positions4659 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45301@RTC45301.198713196».rule.agrees⟩

namespace «CA:45302@RTC45302.198713196»
def site := TaxLaw.StatutoryCases.«CA:45302@RTC45302.198713196»
theorem version : site.anchor = { key := "CA:45302@RTC45302.198713196", digest := "68318babe39c12a292a0b7f34329a074968f62936a909ba0ec0fd38b8bd8efeb" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.waste, kind := TaxLaw.CheckCalifornia.RequestKind.redetermination, written := true, specificGrounds := true, daysUntilOrderOrDecision := some 1 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { writingAndSpecificGroundsPresent := true, mayAmendToAddGrounds := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45302@RTC45302.198713196»
theorem «CA:45302@RTC45302.198713196» : Checked TaxLaw.StatutoryCases.«CA:45302@RTC45302.198713196» Registered.positions4660 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45302@RTC45302.198713196».rule.agrees⟩

namespace «CA:45303@RTC45303.198713196»
def site := TaxLaw.StatutoryCases.«CA:45303@RTC45303.198713196»
theorem version : site.anchor = { key := "CA:45303@RTC45303.198713196", digest := "26cd267e032fe3849d374d1d5b0567bda62de7185f2366694f0483e299e3f9e5" } := rfl
def input : site.rule.Facts := { request := { account := TaxLaw.CheckCalifornia.Account.waste, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.other, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }, noticeIssuedDay := 100, filedDay := 132, oralHearingRequestedInPetition := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustReconsider := true, grantOralHearingWithTimeAndPlaceNoticeDays := some 10, evidenceAndArgumentBeforeBoardOrRepresentative := false, notifyCommissionerToo := false, expresslyWritten := false, noticeMethodUnderRTC := none, mayContinueIfNecessary := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45303@RTC45303.198713196»
theorem «CA:45303@RTC45303.198713196» : Checked TaxLaw.StatutoryCases.«CA:45303@RTC45303.198713196» Registered.positions4661 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45303@RTC45303.198713196».rule.agrees⟩

namespace «CA:45305@RTC45305.198713196»
def site := TaxLaw.StatutoryCases.«CA:45305@RTC45305.198713196»
theorem version : site.anchor = { key := "CA:45305@RTC45305.198713196", digest := "c1d534954434f80811760bbde2c2a375ed69843124ab2b2f791ecfd2d81ddb58" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.waste, orderOrDecisionOnRedetermination := true, insuranceDeficiencyAssessment := false, addressedToPetitioner := true, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, notice := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 100 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { statutoryFinalityDay := 130, thisSectionMakesResultingAssessmentPayableThen := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45305@RTC45305.198713196»
theorem «CA:45305@RTC45305.198713196» : Checked TaxLaw.StatutoryCases.«CA:45305@RTC45305.198713196» Registered.positions4663 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45305@RTC45305.198713196».rule.agrees⟩

namespace «CA:45306@RTC45306.198713196»
def site := TaxLaw.StatutoryCases.«CA:45306@RTC45306.198713196»
theorem version : site.anchor = { key := "CA:45306@RTC45306.198713196", digest := "4716f56707f001be604f0b5b1c701ce936e86763d00aba402298733f66815575" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.waste, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, finalDay := 130, consecutiveHolidaysStartingOnFinalDay := 2, principalCents := 50000, paidOrCreditedToPrincipal := [(132, 20000), (133, 30000)], asOfEndOfDay := 140 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { determinationDueInFullOnFinalityDay := 130, lastTimelyPaymentDay := 132, addedPenaltyTenthsOfCent := 30000, remittanceAndCopy := TaxLaw.CheckCalifornia.NoticeRemittance.noAdditionalDirectionHere }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45306@RTC45306.198713196»
theorem «CA:45306@RTC45306.198713196» : Checked TaxLaw.StatutoryCases.«CA:45306@RTC45306.198713196» Registered.positions4664 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45306@RTC45306.198713196».rule.agrees⟩

namespace «CA:45307@RTC45307.202449992»
def site := TaxLaw.StatutoryCases.«CA:45307@RTC45307.202449992»
theorem version : site.anchor = { key := "CA:45307@RTC45307.202449992", digest := "255ad6bac167a5bc371d1d00e8b4eeb63fe74866dd97f9afbc01966d37bc0bde" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.waste, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.redeterminationArticle, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45307@RTC45307.202449992»
theorem «CA:45307@RTC45307.202449992» : Checked TaxLaw.StatutoryCases.«CA:45307@RTC45307.202449992» Registered.positions4665 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45307@RTC45307.202449992».rule.agrees⟩

namespace «CA:45608@RTC45608.1996100313»
def site := TaxLaw.StatutoryCases.«CA:45608@RTC45608.1996100313»
theorem version : site.anchor = { key := "CA:45608@RTC45608.1996100313", digest := "eb33adf48076e3c2508c1e6e34e3870919fd987f68f6304534c4e79f6be8b18e" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.waste, debtorIsPartnership := true, writtenAgreement := true, titleToAllBusinessAssetsInPartnershipNameRequired := true, applicantFurnishedToAgencyAt := TaxLaw.CheckCalifornia.FurnishedAt.sellerPermitApplication }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.FirmProtection.preserveCorporations16307cAndD)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45608@RTC45608.1996100313»
theorem «CA:45608@RTC45608.1996100313» : Checked TaxLaw.StatutoryCases.«CA:45608@RTC45608.1996100313» Registered.positions4693 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45608@RTC45608.1996100313».rule.agrees⟩

namespace «CA:45656@RTC45656.199842011»
def site := TaxLaw.StatutoryCases.«CA:45656@RTC45656.199842011»
theorem version : site.anchor = { key := "CA:45656@RTC45656.199842011", digest := "0d83169886ed419e92ab28c2fab3615347996f6aa9ad6f273af5ff95bf4c2bbc" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.waste, overpaidCents := 2100, insurerOrSurplusLineBroker := true, agencyFoundIntentional := false, agencyFoundCareless := false, agencyFoundOutsideBonaFideOrderlyDischargeOfReasonablySupposedLiability := false, filedRefundClaim := true, claimantRequestedDeferral := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { allInterestOnOverpaymentForbidden := false, mayConditionDeferralOnWaiverLimitedToRequestedPeriod := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45656@RTC45656.199842011»
theorem «CA:45656@RTC45656.199842011» : Checked TaxLaw.StatutoryCases.«CA:45656@RTC45656.199842011» Registered.positions4707 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45656@RTC45656.199842011».rule.agrees⟩

namespace «CA:45701@RTC45701.198713196»
def site := TaxLaw.StatutoryCases.«CA:45701@RTC45701.198713196»
theorem version : site.anchor = { key := "CA:45701@RTC45701.198713196", digest := "5875b3c5c88f8d8c3f194b225fc3e11f0b62a3a29bf518f2aa283e8964322681" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.waste, defendant := TaxLaw.CheckCalifornia.ProcessDefendant.state, conduct := TaxLaw.CheckCalifornia.Restraint.collectFee, agencyDeterminedTax := true, collectingPropertyTaxInBankruptcy := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { thisSectionForbidsIssuingRestraint := true, countyMayRequestReasonableAttorneyFees := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45701@RTC45701.198713196»
theorem «CA:45701@RTC45701.198713196» : Checked TaxLaw.StatutoryCases.«CA:45701@RTC45701.198713196» Registered.positions4709 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45701@RTC45701.198713196».rule.agrees⟩

namespace «CA:45706@RTC45706.198713196»
def site := TaxLaw.StatutoryCases.«CA:45706@RTC45706.198713196»
theorem version : site.anchor = { key := "CA:45706@RTC45706.198713196", digest := "e656642a6f865dadf5739268e3abcdb47f8ae00951b7e484320d7b25082fa140" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.waste, judgmentForPlaintiff := true, judgmentAgainstFTB := false, rtcCauseOfAction := 0, awardedCents := 10000, status := TaxLaw.CheckCalifornia.TaxpayerStatus.normal, balances := [{ account := TaxLaw.CheckCalifornia.Account.waste, category := TaxLaw.CheckCalifornia.DebtKind.fee, dueCents := 2000, payable := true }, { account := TaxLaw.CheckCalifornia.Account.waste, category := TaxLaw.CheckCalifornia.DebtKind.interest, dueCents := 200, payable := true }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { creditFirstCents := 2000, refundBalanceCents := 8000, refundTo := TaxLaw.CheckCalifornia.TaxRecipient.plaintiff, thisSectionRequiresTreasurerOnControllerWarrant := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45706@RTC45706.198713196»
theorem «CA:45706@RTC45706.198713196» : Checked TaxLaw.StatutoryCases.«CA:45706@RTC45706.198713196» Registered.positions4714 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45706@RTC45706.198713196».rule.agrees⟩

namespace «CA:45708@RTC45708.198713196»
def site := TaxLaw.StatutoryCases.«CA:45708@RTC45708.198713196»
theorem version : site.anchor = { key := "CA:45708@RTC45708.198713196", digest := "aad5bb5f89bde18983f4130a10e67fb76bdc430d30bc00a3c43a85e766cc4ad6" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.waste, defendant := TaxLaw.CheckCalifornia.DefendantAuthority.taxAgency, recoveryOfPaidItem := some (TaxLaw.CheckCalifornia.PaidItem.fee), rtcCauseOfAction := 0, payerId := 1, broughtById := 2, inNameOfId := 2, assignments := [{ assigneeId := 2, acquiredUnderlyingBusiness := false, succeededToInterestByAcquisition := false }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { assigneeBar := true, separateOtherPayerBar := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45708@RTC45708.198713196»
theorem «CA:45708@RTC45708.198713196» : Checked TaxLaw.StatutoryCases.«CA:45708@RTC45708.198713196» Registered.positions4716 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45708@RTC45708.198713196».rule.agrees⟩

namespace «CA:45753@RTC45753.199860942»
def site := TaxLaw.StatutoryCases.«CA:45753@RTC45753.199860942»
theorem version : site.anchor = { key := "CA:45753@RTC45753.199860942", digest := "1a62771ab171a482446eb55cb65eb8687124b42a025f83f946c0a5d6db397492" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.waste, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralMustProsecuteCivilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45753@RTC45753.199860942»
theorem «CA:45753@RTC45753.199860942» : Checked TaxLaw.StatutoryCases.«CA:45753@RTC45753.199860942» Registered.positions4719 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45753@RTC45753.199860942».rule.agrees⟩

namespace «CA:45754@RTC45754.2015303501»
def site := TaxLaw.StatutoryCases.«CA:45754@RTC45754.2015303501»
theorem version : site.anchor = { key := "CA:45754@RTC45754.2015303501", digest := "bbcfa8244d75972cb2390987d7710aa67433c6ea52685ebdbc94f55a7616aa07" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.waste, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.CourtEffect.courtMayOrderVenueChange)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45754@RTC45754.2015303501»
theorem «CA:45754@RTC45754.2015303501» : Checked TaxLaw.StatutoryCases.«CA:45754@RTC45754.2015303501» Registered.positions4720 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45754@RTC45754.2015303501».rule.agrees⟩

namespace «CA:45854@RTC45854.198713196»
def site := TaxLaw.StatutoryCases.«CA:45854@RTC45854.198713196»
theorem version : site.anchor = { key := "CA:45854@RTC45854.198713196", digest := "8bdb22b829c7ef93886d6107c30a5497cc74aea94b0189dc920755cfa7c7a37a" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.waste, noticeRequiredInPart := true, partProvidesForMailOrService := true, specificMethodOtherwiseRequired := false, administrativeOrCourtProceeding := true, certifyingParty := TaxLaw.CheckCalifornia.Officer.agencyEmployee, methodStatedOnCertificate := TaxLaw.CheckCalifornia.Delivery.mail }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { primaFacieProofOfFactAndRegularity := true, mayMailOrServePersonallyLikeDeficiencyNotice := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45854@RTC45854.198713196»
theorem «CA:45854@RTC45854.198713196» : Checked TaxLaw.StatutoryCases.«CA:45854@RTC45854.198713196» Registered.positions4726 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45854@RTC45854.198713196».rule.agrees⟩

namespace «CA:45855.6.1@RTC45855.6.1.201410537»
def site := TaxLaw.StatutoryCases.«CA:45855.6.1@RTC45855.6.1.201410537»
theorem version : site.anchor = { key := "CA:45855.6.1@RTC45855.6.1.201410537", digest := "996932d80ad636fa09685fa7a06fe7309207a9c26fd2f5918afea48bcd37ef28" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.waste, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, charge := TaxLaw.CheckCalifornia.AuditCharge.prc48000, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45855.6.1@RTC45855.6.1.201410537»
theorem «CA:45855.6.1@RTC45855.6.1.201410537» : Checked TaxLaw.StatutoryCases.«CA:45855.6.1@RTC45855.6.1.201410537» Registered.positions4728 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45855.6.1@RTC45855.6.1.201410537».rule.agrees⟩

namespace «CA:45855.6.2@RTC45855.6.2.201410538»
def site := TaxLaw.StatutoryCases.«CA:45855.6.2@RTC45855.6.2.201410538»
theorem version : site.anchor = { key := "CA:45855.6.2@RTC45855.6.2.201410538", digest := "d01a37f360911c86ae82922dddc91cae5488bda708f3f3505919c9bd59d35d7e" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.waste, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, selectedByAgency := true, additionalCriteriaImposed := false, agencyIdentified := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactionsOrActivities, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionOrActivitySchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], examinedForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], madeAvailableForVerification := [TaxLaw.CheckCalifornia.AuditMaterial.computations] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { agencyMustIdentify := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactionsOrActivities, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionOrActivitySchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], participantMustReviewForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], participantMustMakeAvailable := [TaxLaw.CheckCalifornia.AuditMaterial.computations, TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], agencyRequirementsIdentified := true, examinationComplete := true, disclosureComplete := false, sameInformationRequiredInOtherAudits := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45855.6.2@RTC45855.6.2.201410538»
theorem «CA:45855.6.2@RTC45855.6.2.201410538» : Checked TaxLaw.StatutoryCases.«CA:45855.6.2@RTC45855.6.2.201410538» Registered.positions4729 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45855.6.2@RTC45855.6.2.201410538».rule.agrees⟩

namespace «CA:45855.6.3@RTC45855.6.3.201410539»
def site := TaxLaw.StatutoryCases.«CA:45855.6.3@RTC45855.6.3.201410539»
theorem version : site.anchor = { key := "CA:45855.6.3@RTC45855.6.3.201410539", digest := "e14ecc7a01607b4860f1850b27a4fcfe0332de8d52f13b5ea10fd231a66a71b4" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.waste, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, assertedPowerUnderRTC := 45852, requested := TaxLaw.CheckCalifornia.AuditMaterial.records }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ReservedPower.managedAuditDoesNotLimitExamination 45852)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45855.6.3@RTC45855.6.3.201410539»
theorem «CA:45855.6.3@RTC45855.6.3.201410539» : Checked TaxLaw.StatutoryCases.«CA:45855.6.3@RTC45855.6.3.201410539» Registered.positions4730 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45855.6.3@RTC45855.6.3.201410539».rule.agrees⟩

namespace «CA:45855.6.4@RTC45855.6.4.201410540»
def site := TaxLaw.StatutoryCases.«CA:45855.6.4@RTC45855.6.4.201410540»
theorem version : site.anchor = { key := "CA:45855.6.4@RTC45855.6.4.201410540", digest := "f17b2ba19cad82ef8f35382b3bea1ac0f4506afb2496d02fe66f688c05f99e76" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.waste, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, beganManagedAudit := true, completed := true, verifiedByAgency := true, agreementVoidedByAgency := false, failedRequirementNumbers := [], periodStart := 1, periodEnd := 90, liabilityDay := 90, unpaidCents := 10000, ordinaryAnnualBasisPoints := 900, instructedPaymentStart := 95, instructedPaymentEnd := 105 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { reducedRateHalfBasisPoints := some 900, mustPayLiabilityAndInterestWithin := some (95, 105), agencyMayResumeExaminationUnderLaw := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45855.6.4@RTC45855.6.4.201410540»
theorem «CA:45855.6.4@RTC45855.6.4.201410540» : Checked TaxLaw.StatutoryCases.«CA:45855.6.4@RTC45855.6.4.201410540» Registered.positions4731 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45855.6.4@RTC45855.6.4.201410540».rule.agrees⟩

namespace «CA:45855.6@RTC45855.6.201410536»
def site := TaxLaw.StatutoryCases.«CA:45855.6@RTC45855.6.201410536»
theorem version : site.anchor = { key := "CA:45855.6@RTC45855.6.201410536", digest := "3cabe9426846574c6cd0f8c0ba063e8bae835e5f68a9af9ad4cd31a1915080ef" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.waste, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, charge := TaxLaw.CheckCalifornia.AuditCharge.prc48000, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:45855.6@RTC45855.6.201410536»
theorem «CA:45855.6@RTC45855.6.201410536» : Checked TaxLaw.StatutoryCases.«CA:45855.6@RTC45855.6.201410536» Registered.positions4732 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:45855.6@RTC45855.6.201410536».rule.agrees⟩

namespace «CA:46001@RTC46001.19913006»
def site := TaxLaw.StatutoryCases.«CA:46001@RTC46001.19913006»
theorem version : site.anchor = { key := "CA:46001@RTC46001.19913006", digest := "59965d3c29e71523daae6d0e7401d9f82f651392f13503be00d19bf6ced5ff5d" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 24", designation := "Oil Spill Response, Prevention, and Administration Fees Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46001@RTC46001.19913006»
theorem «CA:46001@RTC46001.19913006» : Checked TaxLaw.StatutoryCases.«CA:46001@RTC46001.19913006» Registered.positions4768 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46001@RTC46001.19913006».rule.agrees⟩

namespace «CA:46161@RTC46161.200092358»
def site := TaxLaw.StatutoryCases.«CA:46161@RTC46161.200092358»
theorem version : site.anchor = { key := "CA:46161@RTC46161.200092358", digest := "a9ef9fce9c91333f929eaee5c80c7f52e4aa92507b4b141315462d383dbc7d7e" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, penaltySection := "46160", penaltySubdivision := "e", reliefSought := true, filedFactualStatementUnderPenaltyOfPerjury := true, agencyFoundReasonableCause := true, agencyFoundCircumstancesBeyondControl := true, agencyFoundOrdinaryCare := true, agencyFoundAbsenceOfWillfulNeglect := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustRelieveOnAgencyFindings := true, swornFactualStatementStillDueUnderThisSection := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46161@RTC46161.200092358»
theorem «CA:46161@RTC46161.200092358» : Checked TaxLaw.StatutoryCases.«CA:46161@RTC46161.200092358» Registered.positions4810 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46161@RTC46161.200092358».rule.agrees⟩

namespace «CA:46202@RTC46202.202449996»
def site := TaxLaw.StatutoryCases.«CA:46202@RTC46202.202449996»
theorem version : site.anchor = { key := "CA:46202@RTC46202.202449996", digest := "ba62353a7f22f0131506c4c12b5f6a344cc04b1dd1b026c8d6d19dacc4bceda3" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.deficiency, recipient := TaxLaw.CheckCalifornia.NoticeParty.feePayer, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [TaxLaw.CheckCalifornia.ServiceComponent.determination], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46202@RTC46202.202449996»
theorem «CA:46202@RTC46202.202449996» : Checked TaxLaw.StatutoryCases.«CA:46202@RTC46202.202449996» Registered.positions4815 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46202@RTC46202.202449996».rule.agrees⟩

namespace «CA:46254@RTC46254.19913006»
def site := TaxLaw.StatutoryCases.«CA:46254@RTC46254.19913006»
theorem version : site.anchor = { key := "CA:46254@RTC46254.19913006", digest := "909325d2c26edb0f18d8599e5386100db840d91c329f7b7227bf1f0b3f1865bb" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, party := TaxLaw.CheckCalifornia.OmissionParty.other, requiredReturnOrReport := TaxLaw.CheckCalifornia.FilingStatus.neglectedOrRefused, cause := { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := true, intentToDefraud := true, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }, assessedTaxOrFeeCents := 10001, otherNonPenaltyAmountRequiredCents := 0 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { additionalHundredthsOfCent := 250025, cumulativeWithBasePenaltyUnderRTC := 46251 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46254@RTC46254.19913006»
theorem «CA:46254@RTC46254.19913006» : Checked TaxLaw.StatutoryCases.«CA:46254@RTC46254.19913006» Registered.positions4822 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46254@RTC46254.19913006».rule.agrees⟩

namespace «CA:46255@RTC46255.2024499100»
def site := TaxLaw.StatutoryCases.«CA:46255@RTC46255.2024499100»
theorem version : site.anchor = { key := "CA:46255@RTC46255.2024499100", digest := "da823030522ea4d3f7074aa1f73d4f5a2004669bbeb6e3f9de3a2aae3b4ee207" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.nonfilingEstimate, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [TaxLaw.CheckCalifornia.ServiceComponent.estimate, TaxLaw.CheckCalifornia.ServiceComponent.determination, TaxLaw.CheckCalifornia.ServiceComponent.penalty], servePromptlyAfterDetermination := true, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46255@RTC46255.2024499100»
theorem «CA:46255@RTC46255.2024499100» : Checked TaxLaw.StatutoryCases.«CA:46255@RTC46255.2024499100» Registered.positions4823 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46255@RTC46255.2024499100».rule.agrees⟩

namespace «CA:46351@RTC46351.19913006»
def site := TaxLaw.StatutoryCases.«CA:46351@RTC46351.19913006»
theorem version : site.anchor = { key := "CA:46351@RTC46351.19913006", digest := "c4516023eaac11d52889ea06afade3233273687f638b5e8ca2c6aaaccaa2b32e" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.feePayer, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.PetitionDisposition.rightToPetition 132 false false)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46351@RTC46351.19913006»
theorem «CA:46351@RTC46351.19913006» : Checked TaxLaw.StatutoryCases.«CA:46351@RTC46351.19913006» Registered.positions4828 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46351@RTC46351.19913006».rule.agrees⟩

namespace «CA:46352@RTC46352.19913006»
def site := TaxLaw.StatutoryCases.«CA:46352@RTC46352.19913006»
theorem version : site.anchor = { key := "CA:46352@RTC46352.19913006", digest := "9845f7b6c276026b9d437321fe50af8e8e8ffb6c07f3abf60c377a9d02344a64" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, kind := TaxLaw.CheckCalifornia.RequestKind.redetermination, written := true, specificGrounds := true, daysUntilOrderOrDecision := some 1 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { writingAndSpecificGroundsPresent := true, mayAmendToAddGrounds := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46352@RTC46352.19913006»
theorem «CA:46352@RTC46352.19913006» : Checked TaxLaw.StatutoryCases.«CA:46352@RTC46352.19913006» Registered.positions4829 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46352@RTC46352.19913006».rule.agrees⟩

namespace «CA:46353@RTC46353.19913006»
def site := TaxLaw.StatutoryCases.«CA:46353@RTC46353.19913006»
theorem version : site.anchor = { key := "CA:46353@RTC46353.19913006", digest := "74bbd2cfb83ccdd8bd08ff00790d3f7290ad3c22012ec582a856eaca26b74df1" } := rfl
def input : site.rule.Facts := { request := { account := TaxLaw.CheckCalifornia.Account.oil, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.feePayer, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }, noticeIssuedDay := 100, filedDay := 132, oralHearingRequestedInPetition := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustReconsider := true, grantOralHearingWithTimeAndPlaceNoticeDays := some 10, evidenceAndArgumentBeforeBoardOrRepresentative := false, notifyCommissionerToo := false, expresslyWritten := false, noticeMethodUnderRTC := none, mayContinueIfNecessary := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46353@RTC46353.19913006»
theorem «CA:46353@RTC46353.19913006» : Checked TaxLaw.StatutoryCases.«CA:46353@RTC46353.19913006» Registered.positions4830 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46353@RTC46353.19913006».rule.agrees⟩

namespace «CA:46355@RTC46355.19913006»
def site := TaxLaw.StatutoryCases.«CA:46355@RTC46355.19913006»
theorem version : site.anchor = { key := "CA:46355@RTC46355.19913006", digest := "942e23ab8a33f286b8308594e49f3e574b7b0a47f42f2a5381c1b4a3bbc136cc" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, orderOrDecisionOnRedetermination := true, insuranceDeficiencyAssessment := false, addressedToPetitioner := true, recipient := TaxLaw.CheckCalifornia.NoticeParty.feePayer, notice := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 100 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { statutoryFinalityDay := 130, thisSectionMakesResultingAssessmentPayableThen := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46355@RTC46355.19913006»
theorem «CA:46355@RTC46355.19913006» : Checked TaxLaw.StatutoryCases.«CA:46355@RTC46355.19913006» Registered.positions4832 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46355@RTC46355.19913006».rule.agrees⟩

namespace «CA:46356@RTC46356.19913006»
def site := TaxLaw.StatutoryCases.«CA:46356@RTC46356.19913006»
theorem version : site.anchor = { key := "CA:46356@RTC46356.19913006", digest := "a0e8b4b1d6b3d37d567a29747db68b6c4907cd955313fe3570c2f095a243f19c" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, finalDay := 130, consecutiveHolidaysStartingOnFinalDay := 2, principalCents := 50000, paidOrCreditedToPrincipal := [(132, 20000), (133, 30000)], asOfEndOfDay := 140 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { determinationDueInFullOnFinalityDay := 130, lastTimelyPaymentDay := 132, addedPenaltyTenthsOfCent := 30000, remittanceAndCopy := TaxLaw.CheckCalifornia.NoticeRemittance.noAdditionalDirectionHere }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46356@RTC46356.19913006»
theorem «CA:46356@RTC46356.19913006» : Checked TaxLaw.StatutoryCases.«CA:46356@RTC46356.19913006» Registered.positions4833 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46356@RTC46356.19913006».rule.agrees⟩

namespace «CA:46357@RTC46357.2024499102»
def site := TaxLaw.StatutoryCases.«CA:46357@RTC46357.2024499102»
theorem version : site.anchor = { key := "CA:46357@RTC46357.2024499102", digest := "5a614fa88223a95e67ba51bf5eb25b756813a0bc0bb2d8f67c0f72a22e32afdf" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.redeterminationArticle, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46357@RTC46357.2024499102»
theorem «CA:46357@RTC46357.2024499102» : Checked TaxLaw.StatutoryCases.«CA:46357@RTC46357.2024499102» Registered.positions4834 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46357@RTC46357.2024499102».rule.agrees⟩

namespace «CA:46463@RTC46463.1996100314»
def site := TaxLaw.StatutoryCases.«CA:46463@RTC46463.1996100314»
theorem version : site.anchor = { key := "CA:46463@RTC46463.1996100314", digest := "e539c7e1b56c84d0f0b2430442667a5f771dda73d1e0f41c471eebf5b15b3fc9" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, debtorIsPartnership := true, writtenAgreement := true, titleToAllBusinessAssetsInPartnershipNameRequired := true, applicantFurnishedToAgencyAt := TaxLaw.CheckCalifornia.FurnishedAt.sellerPermitApplication }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.FirmProtection.preserveCorporations16307cAndD)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46463@RTC46463.1996100314»
theorem «CA:46463@RTC46463.1996100314» : Checked TaxLaw.StatutoryCases.«CA:46463@RTC46463.1996100314» Registered.positions4860 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46463@RTC46463.1996100314».rule.agrees⟩

namespace «CA:46503@RTC46503.19913006»
def site := TaxLaw.StatutoryCases.«CA:46503@RTC46503.19913006»
theorem version : site.anchor = { key := "CA:46503@RTC46503.19913006", digest := "59732c43e67d7b1cff4861fce7792b138855c457b5ab8068cdc5e7ef71207150" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, kind := TaxLaw.CheckCalifornia.RequestKind.taxRefund, inWriting := true, identifiesSpecificGrounds := true, signature := TaxLaw.CheckCalifornia.Signature.claimant, classMembers := [] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ClaimForm.meetsThisSectionsForm)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46503@RTC46503.19913006»
theorem «CA:46503@RTC46503.19913006» : Checked TaxLaw.StatutoryCases.«CA:46503@RTC46503.19913006» Registered.positions4872 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46503@RTC46503.19913006».rule.agrees⟩

namespace «CA:46507@RTC46507.199842012»
def site := TaxLaw.StatutoryCases.«CA:46507@RTC46507.199842012»
theorem version : site.anchor = { key := "CA:46507@RTC46507.199842012", digest := "d9ddb712b2d8333763932d27c1c80ea5ba4a88bfd13a428228b54b1b218cf317" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, overpaidCents := 2100, insurerOrSurplusLineBroker := true, agencyFoundIntentional := false, agencyFoundCareless := false, agencyFoundOutsideBonaFideOrderlyDischargeOfReasonablySupposedLiability := false, filedRefundClaim := true, claimantRequestedDeferral := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { allInterestOnOverpaymentForbidden := false, mayConditionDeferralOnWaiverLimitedToRequestedPeriod := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46507@RTC46507.199842012»
theorem «CA:46507@RTC46507.199842012» : Checked TaxLaw.StatutoryCases.«CA:46507@RTC46507.199842012» Registered.positions4876 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46507@RTC46507.199842012».rule.agrees⟩

namespace «CA:46521@RTC46521.19913006»
def site := TaxLaw.StatutoryCases.«CA:46521@RTC46521.19913006»
theorem version : site.anchor = { key := "CA:46521@RTC46521.19913006", digest := "1a5883686ae5b351bbc5081c83569a7a1ba7bbb469664abaa142213003d4c1df" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, defendant := TaxLaw.CheckCalifornia.ProcessDefendant.state, conduct := TaxLaw.CheckCalifornia.Restraint.collectFee, agencyDeterminedTax := true, collectingPropertyTaxInBankruptcy := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { thisSectionForbidsIssuingRestraint := true, countyMayRequestReasonableAttorneyFees := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46521@RTC46521.19913006»
theorem «CA:46521@RTC46521.19913006» : Checked TaxLaw.StatutoryCases.«CA:46521@RTC46521.19913006» Registered.positions4880 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46521@RTC46521.19913006».rule.agrees⟩

namespace «CA:46526@RTC46526.19913006»
def site := TaxLaw.StatutoryCases.«CA:46526@RTC46526.19913006»
theorem version : site.anchor = { key := "CA:46526@RTC46526.19913006", digest := "14c25573d37367f0ae845fda36559e2a61dda67fb87039f78c746c93c1029c69" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, judgmentForPlaintiff := true, judgmentAgainstFTB := false, rtcCauseOfAction := 0, awardedCents := 10000, status := TaxLaw.CheckCalifornia.TaxpayerStatus.normal, balances := [{ account := TaxLaw.CheckCalifornia.Account.oil, category := TaxLaw.CheckCalifornia.DebtKind.fee, dueCents := 2000, payable := true }, { account := TaxLaw.CheckCalifornia.Account.oil, category := TaxLaw.CheckCalifornia.DebtKind.interest, dueCents := 200, payable := true }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { creditFirstCents := 2000, refundBalanceCents := 8000, refundTo := TaxLaw.CheckCalifornia.TaxRecipient.plaintiff, thisSectionRequiresTreasurerOnControllerWarrant := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46526@RTC46526.19913006»
theorem «CA:46526@RTC46526.19913006» : Checked TaxLaw.StatutoryCases.«CA:46526@RTC46526.19913006» Registered.positions4885 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46526@RTC46526.19913006».rule.agrees⟩

namespace «CA:46528@RTC46528.19913006»
def site := TaxLaw.StatutoryCases.«CA:46528@RTC46528.19913006»
theorem version : site.anchor = { key := "CA:46528@RTC46528.19913006", digest := "503c82fc36040f2607c54ad7719acd5a39670d767e38b1e95131500a514dc9e8" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, defendant := TaxLaw.CheckCalifornia.DefendantAuthority.taxAgency, recoveryOfPaidItem := some (TaxLaw.CheckCalifornia.PaidItem.fee), rtcCauseOfAction := 0, payerId := 1, broughtById := 2, inNameOfId := 2, assignments := [{ assigneeId := 2, acquiredUnderlyingBusiness := false, succeededToInterestByAcquisition := false }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { assigneeBar := true, separateOtherPayerBar := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46528@RTC46528.19913006»
theorem «CA:46528@RTC46528.19913006» : Checked TaxLaw.StatutoryCases.«CA:46528@RTC46528.19913006» Registered.positions4887 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46528@RTC46528.19913006».rule.agrees⟩

namespace «CA:46542@RTC46542.199860945»
def site := TaxLaw.StatutoryCases.«CA:46542@RTC46542.199860945»
theorem version : site.anchor = { key := "CA:46542@RTC46542.199860945", digest := "088cf7a06fc15eba17c6a43fcf6fd8d5e233ac932e16cbeedc6e5f432c4ea1a0" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.CourtEffect.courtMayOrderVenueChange)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46542@RTC46542.199860945»
theorem «CA:46542@RTC46542.199860945» : Checked TaxLaw.StatutoryCases.«CA:46542@RTC46542.199860945» Registered.positions4895 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46542@RTC46542.199860945».rule.agrees⟩

namespace «CA:46543@RTC46543.199860946»
def site := TaxLaw.StatutoryCases.«CA:46543@RTC46543.199860946»
theorem version : site.anchor = { key := "CA:46543@RTC46543.199860946", digest := "8a50e5385a8857d2bd22133afaad38f8c34362856724045f7853f98bad85fd46" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralMustProsecuteCivilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46543@RTC46543.199860946»
theorem «CA:46543@RTC46543.199860946» : Checked TaxLaw.StatutoryCases.«CA:46543@RTC46543.199860946» Registered.positions4896 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46543@RTC46543.199860946».rule.agrees⟩

namespace «CA:46605@RTC46605.19913006»
def site := TaxLaw.StatutoryCases.«CA:46605@RTC46605.19913006»
theorem version : site.anchor = { key := "CA:46605@RTC46605.19913006", digest := "9c7cf790e7b2e19b19cacfa31ff28eef5ba9e8c590f2f979999dd0af7e55ec4d" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, noticeRequiredInPart := true, partProvidesForMailOrService := true, specificMethodOtherwiseRequired := false, administrativeOrCourtProceeding := true, certifyingParty := TaxLaw.CheckCalifornia.Officer.agencyEmployee, methodStatedOnCertificate := TaxLaw.CheckCalifornia.Delivery.mail }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { primaFacieProofOfFactAndRegularity := true, mayMailOrServePersonallyLikeDeficiencyNotice := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46605@RTC46605.19913006»
theorem «CA:46605@RTC46605.19913006» : Checked TaxLaw.StatutoryCases.«CA:46605@RTC46605.19913006» Registered.positions4918 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46605@RTC46605.19913006».rule.agrees⟩

namespace «CA:46607.1@RTC46607.1.201410542»
def site := TaxLaw.StatutoryCases.«CA:46607.1@RTC46607.1.201410542»
theorem version : site.anchor = { key := "CA:46607.1@RTC46607.1.201410542", digest := "149fb20f239493df479475e7c37d44e2b4ffb02fea31a1ce80d76c17c2ff2308" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, charge := TaxLaw.CheckCalifornia.AuditCharge.gov867040, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46607.1@RTC46607.1.201410542»
theorem «CA:46607.1@RTC46607.1.201410542» : Checked TaxLaw.StatutoryCases.«CA:46607.1@RTC46607.1.201410542» Registered.positions4920 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46607.1@RTC46607.1.201410542».rule.agrees⟩

namespace «CA:46607.2@RTC46607.2.201410543»
def site := TaxLaw.StatutoryCases.«CA:46607.2@RTC46607.2.201410543»
theorem version : site.anchor = { key := "CA:46607.2@RTC46607.2.201410543", digest := "41b114de2a1f2db2d8000ba6c01c2e08d74d22c12d076cb35f7c6c77829e7ab3" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, selectedByAgency := true, additionalCriteriaImposed := false, agencyIdentified := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactionsOrActivities, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionOrActivitySchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], examinedForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], madeAvailableForVerification := [TaxLaw.CheckCalifornia.AuditMaterial.computations] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { agencyMustIdentify := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactionsOrActivities, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionOrActivitySchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], participantMustReviewForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], participantMustMakeAvailable := [TaxLaw.CheckCalifornia.AuditMaterial.computations, TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], agencyRequirementsIdentified := true, examinationComplete := true, disclosureComplete := false, sameInformationRequiredInOtherAudits := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46607.2@RTC46607.2.201410543»
theorem «CA:46607.2@RTC46607.2.201410543» : Checked TaxLaw.StatutoryCases.«CA:46607.2@RTC46607.2.201410543» Registered.positions4921 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46607.2@RTC46607.2.201410543».rule.agrees⟩

namespace «CA:46607.3@RTC46607.3.201410544»
def site := TaxLaw.StatutoryCases.«CA:46607.3@RTC46607.3.201410544»
theorem version : site.anchor = { key := "CA:46607.3@RTC46607.3.201410544", digest := "70d333b01fd24c55f11303acf4420a852de65b19a6105614455f6edeb5b681e9" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, assertedPowerUnderRTC := 46603, requested := TaxLaw.CheckCalifornia.AuditMaterial.records }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ReservedPower.managedAuditDoesNotLimitExamination 46603)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46607.3@RTC46607.3.201410544»
theorem «CA:46607.3@RTC46607.3.201410544» : Checked TaxLaw.StatutoryCases.«CA:46607.3@RTC46607.3.201410544» Registered.positions4922 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46607.3@RTC46607.3.201410544».rule.agrees⟩

namespace «CA:46607.4@RTC46607.4.201410545»
def site := TaxLaw.StatutoryCases.«CA:46607.4@RTC46607.4.201410545»
theorem version : site.anchor = { key := "CA:46607.4@RTC46607.4.201410545", digest := "71c21cabb2dd0236c894480394b3f3245e935f4fcd16ee965128caa0c1d7d566" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, beganManagedAudit := true, completed := true, verifiedByAgency := true, agreementVoidedByAgency := false, failedRequirementNumbers := [], periodStart := 1, periodEnd := 90, liabilityDay := 90, unpaidCents := 10000, ordinaryAnnualBasisPoints := 900, instructedPaymentStart := 95, instructedPaymentEnd := 105 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { reducedRateHalfBasisPoints := some 900, mustPayLiabilityAndInterestWithin := some (95, 105), agencyMayResumeExaminationUnderLaw := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46607.4@RTC46607.4.201410545»
theorem «CA:46607.4@RTC46607.4.201410545» : Checked TaxLaw.StatutoryCases.«CA:46607.4@RTC46607.4.201410545» Registered.positions4923 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46607.4@RTC46607.4.201410545».rule.agrees⟩

namespace «CA:46607@RTC46607.201410541»
def site := TaxLaw.StatutoryCases.«CA:46607@RTC46607.201410541»
theorem version : site.anchor = { key := "CA:46607@RTC46607.201410541", digest := "45c02742cd8310d0ae5b5a509f11c0c30f88da49c01828ed8f60a9f520f2cd22" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.oil, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, charge := TaxLaw.CheckCalifornia.AuditCharge.gov867040, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:46607@RTC46607.201410541»
theorem «CA:46607@RTC46607.201410541» : Checked TaxLaw.StatutoryCases.«CA:46607@RTC46607.201410541» Registered.positions4924 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:46607@RTC46607.201410541».rule.agrees⟩

namespace «CA:4807@RTC4807.199849725»
def site := TaxLaw.StatutoryCases.«CA:4807@RTC4807.199849725»
theorem version : site.anchor = { key := "CA:4807@RTC4807.199849725", digest := "9eebb22885fb399288c6dd592bd1dbba8f1de9c74107999fc5aee6ec78a2c532" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.stateProperty, defendant := TaxLaw.CheckCalifornia.ProcessDefendant.county, conduct := TaxLaw.CheckCalifornia.Restraint.collectTax, agencyDeterminedTax := true, collectingPropertyTaxInBankruptcy := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { thisSectionForbidsIssuingRestraint := true, countyMayRequestReasonableAttorneyFees := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:4807@RTC4807.199849725»
theorem «CA:4807@RTC4807.199849725» : Checked TaxLaw.StatutoryCases.«CA:4807@RTC4807.199849725» Registered.positions5016 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:4807@RTC4807.199849725».rule.agrees⟩

namespace «CA:50101@RTC50101.198914426»
def site := TaxLaw.StatutoryCases.«CA:50101@RTC50101.198914426»
theorem version : site.anchor = { key := "CA:50101@RTC50101.198914426", digest := "681b4dd68976aba5d72d3a746273f1ccd70284e90bba3ef813712bd8f741c0e0" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 26", designation := "Underground Storage Tank Maintenance Fee Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50101@RTC50101.198914426»
theorem «CA:50101@RTC50101.198914426» : Checked TaxLaw.StatutoryCases.«CA:50101@RTC50101.198914426» Registered.positions5086 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50101@RTC50101.198914426».rule.agrees⟩

namespace «CA:50112.8@RTC50112.8.200092365»
def site := TaxLaw.StatutoryCases.«CA:50112.8@RTC50112.8.200092365»
theorem version : site.anchor = { key := "CA:50112.8@RTC50112.8.200092365", digest := "b98b23baf0606ba40d4aa651dee757e5e78f60ac83c5f9a0619ed281b5bb2334" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.storage, penaltySection := "50112.7", penaltySubdivision := "e", reliefSought := true, filedFactualStatementUnderPenaltyOfPerjury := true, agencyFoundReasonableCause := true, agencyFoundCircumstancesBeyondControl := true, agencyFoundOrdinaryCare := true, agencyFoundAbsenceOfWillfulNeglect := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustRelieveOnAgencyFindings := true, swornFactualStatementStillDueUnderThisSection := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50112.8@RTC50112.8.200092365»
theorem «CA:50112.8@RTC50112.8.200092365» : Checked TaxLaw.StatutoryCases.«CA:50112.8@RTC50112.8.200092365» Registered.positions5108 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50112.8@RTC50112.8.200092365».rule.agrees⟩

namespace «CA:50114@RTC50114.1990136654»
def site := TaxLaw.StatutoryCases.«CA:50114@RTC50114.1990136654»
theorem version : site.anchor = { key := "CA:50114@RTC50114.1990136654", digest := "f9ec27c673996ff297779af8ede5466948a355fef87e2448708cd4fc7aac7d0a" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.storage, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.other, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.PetitionDisposition.rightToPetition 132 false false)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50114@RTC50114.1990136654»
theorem «CA:50114@RTC50114.1990136654» : Checked TaxLaw.StatutoryCases.«CA:50114@RTC50114.1990136654» Registered.positions5114 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50114@RTC50114.1990136654».rule.agrees⟩

namespace «CA:50115@RTC50115.198914426»
def site := TaxLaw.StatutoryCases.«CA:50115@RTC50115.198914426»
theorem version : site.anchor = { key := "CA:50115@RTC50115.198914426", digest := "d038873fafb51b66bfdc0a76b88ac7cd6d7722bf37bea6c2d0f339fae5ee739c" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.storage, kind := TaxLaw.CheckCalifornia.RequestKind.redetermination, written := true, specificGrounds := true, daysUntilOrderOrDecision := some 1 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { writingAndSpecificGroundsPresent := true, mayAmendToAddGrounds := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50115@RTC50115.198914426»
theorem «CA:50115@RTC50115.198914426» : Checked TaxLaw.StatutoryCases.«CA:50115@RTC50115.198914426» Registered.positions5115 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50115@RTC50115.198914426».rule.agrees⟩

namespace «CA:50116@RTC50116.198914426»
def site := TaxLaw.StatutoryCases.«CA:50116@RTC50116.198914426»
theorem version : site.anchor = { key := "CA:50116@RTC50116.198914426", digest := "16faada42cffb180e7a0fc8e5dd826d0b15a304f963d782b5c523f80898ada3e" } := rfl
def input : site.rule.Facts := { request := { account := TaxLaw.CheckCalifornia.Account.storage, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.other, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }, noticeIssuedDay := 100, filedDay := 132, oralHearingRequestedInPetition := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustReconsider := true, grantOralHearingWithTimeAndPlaceNoticeDays := some 10, evidenceAndArgumentBeforeBoardOrRepresentative := false, notifyCommissionerToo := false, expresslyWritten := false, noticeMethodUnderRTC := none, mayContinueIfNecessary := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50116@RTC50116.198914426»
theorem «CA:50116@RTC50116.198914426» : Checked TaxLaw.StatutoryCases.«CA:50116@RTC50116.198914426» Registered.positions5116 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50116@RTC50116.198914426».rule.agrees⟩

namespace «CA:50118@RTC50118.198914426»
def site := TaxLaw.StatutoryCases.«CA:50118@RTC50118.198914426»
theorem version : site.anchor = { key := "CA:50118@RTC50118.198914426", digest := "4ed6e59432f00d610057a7585a2e34f75765127983e211bf931a2af28f6924ea" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.storage, orderOrDecisionOnRedetermination := true, insuranceDeficiencyAssessment := false, addressedToPetitioner := true, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, notice := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 100 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { statutoryFinalityDay := 130, thisSectionMakesResultingAssessmentPayableThen := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50118@RTC50118.198914426»
theorem «CA:50118@RTC50118.198914426» : Checked TaxLaw.StatutoryCases.«CA:50118@RTC50118.198914426» Registered.positions5118 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50118@RTC50118.198914426».rule.agrees⟩

namespace «CA:50119@RTC50119.1990136655»
def site := TaxLaw.StatutoryCases.«CA:50119@RTC50119.1990136655»
theorem version : site.anchor = { key := "CA:50119@RTC50119.1990136655", digest := "58e6e66e69019ef3697d34fc9ecc7a2d78a2e699dca733ef3539cdaeddbe0d9f" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.storage, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, finalDay := 130, consecutiveHolidaysStartingOnFinalDay := 2, principalCents := 50000, paidOrCreditedToPrincipal := [(132, 20000), (133, 30000)], asOfEndOfDay := 140 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { determinationDueInFullOnFinalityDay := 130, lastTimelyPaymentDay := 132, addedPenaltyTenthsOfCent := 30000, remittanceAndCopy := TaxLaw.CheckCalifornia.NoticeRemittance.noAdditionalDirectionHere }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50119@RTC50119.1990136655»
theorem «CA:50119@RTC50119.1990136655» : Checked TaxLaw.StatutoryCases.«CA:50119@RTC50119.1990136655» Registered.positions5119 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50119@RTC50119.1990136655».rule.agrees⟩

namespace «CA:50120@RTC50120.2024499108»
def site := TaxLaw.StatutoryCases.«CA:50120@RTC50120.2024499108»
theorem version : site.anchor = { key := "CA:50120@RTC50120.2024499108", digest := "a21a921253129f33834ff1686e36e6f11217c9d712664eaf5b6cae3a01ffc8ee" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.storage, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.redeterminationArticle, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50120@RTC50120.2024499108»
theorem «CA:50120@RTC50120.2024499108» : Checked TaxLaw.StatutoryCases.«CA:50120@RTC50120.2024499108» Registered.positions5124 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50120@RTC50120.2024499108».rule.agrees⟩

namespace «CA:50138.5@RTC50138.5.1996100315»
def site := TaxLaw.StatutoryCases.«CA:50138.5@RTC50138.5.1996100315»
theorem version : site.anchor = { key := "CA:50138.5@RTC50138.5.1996100315", digest := "645fc4fa8c839c4472e2360ab9f10b15729054d50768999e226700f685ccf5d8" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.storage, debtorIsPartnership := true, writtenAgreement := true, titleToAllBusinessAssetsInPartnershipNameRequired := true, applicantFurnishedToAgencyAt := TaxLaw.CheckCalifornia.FurnishedAt.sellerPermitApplication }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.FirmProtection.preserveCorporations16307cAndD)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50138.5@RTC50138.5.1996100315»
theorem «CA:50138.5@RTC50138.5.1996100315» : Checked TaxLaw.StatutoryCases.«CA:50138.5@RTC50138.5.1996100315» Registered.positions5144 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50138.5@RTC50138.5.1996100315».rule.agrees⟩

namespace «CA:50142.2@RTC50142.2.199842013»
def site := TaxLaw.StatutoryCases.«CA:50142.2@RTC50142.2.199842013»
theorem version : site.anchor = { key := "CA:50142.2@RTC50142.2.199842013", digest := "5089523327b1b7cce11069e1558a5229e90fda4e3caabff535dd95998ff76660" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.storage, overpaidCents := 2100, insurerOrSurplusLineBroker := true, agencyFoundIntentional := false, agencyFoundCareless := false, agencyFoundOutsideBonaFideOrderlyDischargeOfReasonablySupposedLiability := false, filedRefundClaim := true, claimantRequestedDeferral := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { allInterestOnOverpaymentForbidden := false, mayConditionDeferralOnWaiverLimitedToRequestedPeriod := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50142.2@RTC50142.2.199842013»
theorem «CA:50142.2@RTC50142.2.199842013» : Checked TaxLaw.StatutoryCases.«CA:50142.2@RTC50142.2.199842013» Registered.positions5159 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50142.2@RTC50142.2.199842013».rule.agrees⟩

namespace «CA:50143@RTC50143.198914426»
def site := TaxLaw.StatutoryCases.«CA:50143@RTC50143.198914426»
theorem version : site.anchor = { key := "CA:50143@RTC50143.198914426", digest := "6b429e7ee174de18691957b218acd3bec9e0fe0685ba89595fe42db7f303552d" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.storage, defendant := TaxLaw.CheckCalifornia.ProcessDefendant.state, conduct := TaxLaw.CheckCalifornia.Restraint.collectFee, agencyDeterminedTax := true, collectingPropertyTaxInBankruptcy := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { thisSectionForbidsIssuingRestraint := true, countyMayRequestReasonableAttorneyFees := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50143@RTC50143.198914426»
theorem «CA:50143@RTC50143.198914426» : Checked TaxLaw.StatutoryCases.«CA:50143@RTC50143.198914426» Registered.positions5161 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50143@RTC50143.198914426».rule.agrees⟩

namespace «CA:50148@RTC50148.198914426»
def site := TaxLaw.StatutoryCases.«CA:50148@RTC50148.198914426»
theorem version : site.anchor = { key := "CA:50148@RTC50148.198914426", digest := "b925c688c3c9efa534cb0cb7e426a999f6e485350196f6ecae5024f8dc751313" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.storage, judgmentForPlaintiff := true, judgmentAgainstFTB := false, rtcCauseOfAction := 50145, awardedCents := 10000, status := TaxLaw.CheckCalifornia.TaxpayerStatus.normal, balances := [{ account := TaxLaw.CheckCalifornia.Account.storage, category := TaxLaw.CheckCalifornia.DebtKind.fee, dueCents := 2000, payable := true }, { account := TaxLaw.CheckCalifornia.Account.storage, category := TaxLaw.CheckCalifornia.DebtKind.interest, dueCents := 200, payable := true }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { creditFirstCents := 2000, refundBalanceCents := 8000, refundTo := TaxLaw.CheckCalifornia.TaxRecipient.plaintiff, thisSectionRequiresTreasurerOnControllerWarrant := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50148@RTC50148.198914426»
theorem «CA:50148@RTC50148.198914426» : Checked TaxLaw.StatutoryCases.«CA:50148@RTC50148.198914426» Registered.positions5167 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50148@RTC50148.198914426».rule.agrees⟩

namespace «CA:50149@RTC50149.198914426»
def site := TaxLaw.StatutoryCases.«CA:50149@RTC50149.198914426»
theorem version : site.anchor = { key := "CA:50149@RTC50149.198914426", digest := "7415767ccbc2a46c5c7c62721bcd2a017943cea45880cd02c81e82192ebd3d85" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.storage, defendant := TaxLaw.CheckCalifornia.DefendantAuthority.taxAgency, recoveryOfPaidItem := some (TaxLaw.CheckCalifornia.PaidItem.fee), rtcCauseOfAction := 50145, payerId := 1, broughtById := 2, inNameOfId := 2, assignments := [{ assigneeId := 2, acquiredUnderlyingBusiness := false, succeededToInterestByAcquisition := false }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { assigneeBar := true, separateOtherPayerBar := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50149@RTC50149.198914426»
theorem «CA:50149@RTC50149.198914426» : Checked TaxLaw.StatutoryCases.«CA:50149@RTC50149.198914426» Registered.positions5168 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50149@RTC50149.198914426».rule.agrees⟩

namespace «CA:50150.1@RTC50150.1.199860949»
def site := TaxLaw.StatutoryCases.«CA:50150.1@RTC50150.1.199860949»
theorem version : site.anchor = { key := "CA:50150.1@RTC50150.1.199860949", digest := "07585bd3e40df1d5a2e29679c7edf651204b8a821a7c8499a13aeb8765c1df74" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.storage, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.CourtEffect.courtMayOrderVenueChange)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50150.1@RTC50150.1.199860949»
theorem «CA:50150.1@RTC50150.1.199860949» : Checked TaxLaw.StatutoryCases.«CA:50150.1@RTC50150.1.199860949» Registered.positions5170 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50150.1@RTC50150.1.199860949».rule.agrees⟩

namespace «CA:50150.2@RTC50150.2.199860950»
def site := TaxLaw.StatutoryCases.«CA:50150.2@RTC50150.2.199860950»
theorem version : site.anchor = { key := "CA:50150.2@RTC50150.2.199860950", digest := "44b3e8b1c7a830e991b58900684d28ba899a4e08fcdd417b3a46058f475a7f08" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.storage, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralMustProsecuteCivilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50150.2@RTC50150.2.199860950»
theorem «CA:50150.2@RTC50150.2.199860950» : Checked TaxLaw.StatutoryCases.«CA:50150.2@RTC50150.2.199860950» Registered.positions5171 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50150.2@RTC50150.2.199860950».rule.agrees⟩

namespace «CA:50155.6.1@RTC50155.6.1.201410547»
def site := TaxLaw.StatutoryCases.«CA:50155.6.1@RTC50155.6.1.201410547»
theorem version : site.anchor = { key := "CA:50155.6.1@RTC50155.6.1.201410547", digest := "b71353d7a8e06b05fc665936217ce9c15a0cc150766475729a152e0f4d781e5c" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.storage, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, charge := TaxLaw.CheckCalifornia.AuditCharge.hsc2529941, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50155.6.1@RTC50155.6.1.201410547»
theorem «CA:50155.6.1@RTC50155.6.1.201410547» : Checked TaxLaw.StatutoryCases.«CA:50155.6.1@RTC50155.6.1.201410547» Registered.positions5179 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50155.6.1@RTC50155.6.1.201410547».rule.agrees⟩

namespace «CA:50155.6.2@RTC50155.6.2.201410548»
def site := TaxLaw.StatutoryCases.«CA:50155.6.2@RTC50155.6.2.201410548»
theorem version : site.anchor = { key := "CA:50155.6.2@RTC50155.6.2.201410548", digest := "4ccd2fa5e62e25811481a23e9fcb44717760d107df33c4ac895da985b978fe44" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.storage, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, selectedByAgency := true, additionalCriteriaImposed := false, agencyIdentified := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactionsOrActivities, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionOrActivitySchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], examinedForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], madeAvailableForVerification := [TaxLaw.CheckCalifornia.AuditMaterial.computations] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { agencyMustIdentify := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactionsOrActivities, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionOrActivitySchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], participantMustReviewForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], participantMustMakeAvailable := [TaxLaw.CheckCalifornia.AuditMaterial.computations, TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], agencyRequirementsIdentified := true, examinationComplete := true, disclosureComplete := false, sameInformationRequiredInOtherAudits := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50155.6.2@RTC50155.6.2.201410548»
theorem «CA:50155.6.2@RTC50155.6.2.201410548» : Checked TaxLaw.StatutoryCases.«CA:50155.6.2@RTC50155.6.2.201410548» Registered.positions5180 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50155.6.2@RTC50155.6.2.201410548».rule.agrees⟩

namespace «CA:50155.6.3@RTC50155.6.3.201410549»
def site := TaxLaw.StatutoryCases.«CA:50155.6.3@RTC50155.6.3.201410549»
theorem version : site.anchor = { key := "CA:50155.6.3@RTC50155.6.3.201410549", digest := "772432f073ff61fc317f7e938c7a801a6a95d34281fde573a3a806a939378b3c" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.storage, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, assertedPowerUnderRTC := 50153, requested := TaxLaw.CheckCalifornia.AuditMaterial.records }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ReservedPower.managedAuditDoesNotLimitExamination 50153)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50155.6.3@RTC50155.6.3.201410549»
theorem «CA:50155.6.3@RTC50155.6.3.201410549» : Checked TaxLaw.StatutoryCases.«CA:50155.6.3@RTC50155.6.3.201410549» Registered.positions5181 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50155.6.3@RTC50155.6.3.201410549».rule.agrees⟩

namespace «CA:50155.6.4@RTC50155.6.4.201410550»
def site := TaxLaw.StatutoryCases.«CA:50155.6.4@RTC50155.6.4.201410550»
theorem version : site.anchor = { key := "CA:50155.6.4@RTC50155.6.4.201410550", digest := "9319fb7964567c5f725f01b7fbea1e9befd1674672989cf8e05f8c697892a809" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.storage, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, beganManagedAudit := true, completed := true, verifiedByAgency := true, agreementVoidedByAgency := false, failedRequirementNumbers := [], periodStart := 1, periodEnd := 90, liabilityDay := 90, unpaidCents := 10000, ordinaryAnnualBasisPoints := 900, instructedPaymentStart := 95, instructedPaymentEnd := 105 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { reducedRateHalfBasisPoints := some 900, mustPayLiabilityAndInterestWithin := some (95, 105), agencyMayResumeExaminationUnderLaw := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50155.6.4@RTC50155.6.4.201410550»
theorem «CA:50155.6.4@RTC50155.6.4.201410550» : Checked TaxLaw.StatutoryCases.«CA:50155.6.4@RTC50155.6.4.201410550» Registered.positions5182 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50155.6.4@RTC50155.6.4.201410550».rule.agrees⟩

namespace «CA:50155.6@RTC50155.6.201410546»
def site := TaxLaw.StatutoryCases.«CA:50155.6@RTC50155.6.201410546»
theorem version : site.anchor = { key := "CA:50155.6@RTC50155.6.201410546", digest := "64146ff9ed2074bb48b288f01d87abfcda9bd001a671cf383a6d18f1631f32fe" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.storage, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, charge := TaxLaw.CheckCalifornia.AuditCharge.hsc2529941, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50155.6@RTC50155.6.201410546»
theorem «CA:50155.6@RTC50155.6.201410546» : Checked TaxLaw.StatutoryCases.«CA:50155.6@RTC50155.6.201410546» Registered.positions5183 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50155.6@RTC50155.6.201410546».rule.agrees⟩

namespace «CA:50155@RTC50155.198914426»
def site := TaxLaw.StatutoryCases.«CA:50155@RTC50155.198914426»
theorem version : site.anchor = { key := "CA:50155@RTC50155.198914426", digest := "376093400a41c56cc107e179a2733012bfc877c281b44173bb3a31ed8276ab01" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.storage, noticeRequiredInPart := true, partProvidesForMailOrService := true, specificMethodOtherwiseRequired := false, administrativeOrCourtProceeding := true, certifyingParty := TaxLaw.CheckCalifornia.Officer.agencyEmployee, methodStatedOnCertificate := TaxLaw.CheckCalifornia.Delivery.mail }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { primaFacieProofOfFactAndRegularity := true, mayMailOrServePersonallyLikeDeficiencyNotice := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:50155@RTC50155.198914426»
theorem «CA:50155@RTC50155.198914426» : Checked TaxLaw.StatutoryCases.«CA:50155@RTC50155.198914426» Registered.positions5184 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:50155@RTC50155.198914426».rule.agrees⟩

namespace «CA:55001@RTC55001.20131772»
def site := TaxLaw.StatutoryCases.«CA:55001@RTC55001.20131772»
theorem version : site.anchor = { key := "CA:55001@RTC55001.20131772", digest := "9d57a370c1603094ec0513b4875a8129c23420cb1b56663737375ff9ccf5eedb" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 30", designation := "Fee Collection Procedures Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:55001@RTC55001.20131772»
theorem «CA:55001@RTC55001.20131772» : Checked TaxLaw.StatutoryCases.«CA:55001@RTC55001.20131772» Registered.positions5334 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:55001@RTC55001.20131772».rule.agrees⟩

namespace «CA:55051@RTC55051.200092371»
def site := TaxLaw.StatutoryCases.«CA:55051@RTC55051.200092371»
theorem version : site.anchor = { key := "CA:55051@RTC55051.200092371", digest := "58957f546306568951fada6625f6511ebf576c3bc4f4d019a9e9c775642cf408" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.feeCollection, penaltySection := "55050", penaltySubdivision := "e", reliefSought := true, filedFactualStatementUnderPenaltyOfPerjury := true, agencyFoundReasonableCause := true, agencyFoundCircumstancesBeyondControl := true, agencyFoundOrdinaryCare := true, agencyFoundAbsenceOfWillfulNeglect := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustRelieveOnAgencyFindings := true, swornFactualStatementStillDueUnderThisSection := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:55051@RTC55051.200092371»
theorem «CA:55051@RTC55051.200092371» : Checked TaxLaw.StatutoryCases.«CA:55051@RTC55051.200092371» Registered.positions5352 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:55051@RTC55051.200092371».rule.agrees⟩

namespace «CA:55081@RTC55081.19924071»
def site := TaxLaw.StatutoryCases.«CA:55081@RTC55081.19924071»
theorem version : site.anchor = { key := "CA:55081@RTC55081.19924071", digest := "1f5fd09320a68a0091f5d5c1ae8b33116b65401dac1a306ed0c5c3565cba064a" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.feeCollection, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.other, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.PetitionDisposition.rightToPetition 132 false false)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:55081@RTC55081.19924071»
theorem «CA:55081@RTC55081.19924071» : Checked TaxLaw.StatutoryCases.«CA:55081@RTC55081.19924071» Registered.positions5359 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:55081@RTC55081.19924071».rule.agrees⟩

namespace «CA:55082@RTC55082.19924071»
def site := TaxLaw.StatutoryCases.«CA:55082@RTC55082.19924071»
theorem version : site.anchor = { key := "CA:55082@RTC55082.19924071", digest := "98eb3ade8999382f52640218fca4d5f50e38d94f3177bb6c37a659484a198b29" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.feeCollection, kind := TaxLaw.CheckCalifornia.RequestKind.redetermination, written := true, specificGrounds := true, daysUntilOrderOrDecision := some 1 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { writingAndSpecificGroundsPresent := true, mayAmendToAddGrounds := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:55082@RTC55082.19924071»
theorem «CA:55082@RTC55082.19924071» : Checked TaxLaw.StatutoryCases.«CA:55082@RTC55082.19924071» Registered.positions5360 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:55082@RTC55082.19924071».rule.agrees⟩

namespace «CA:55083@RTC55083.19924071»
def site := TaxLaw.StatutoryCases.«CA:55083@RTC55083.19924071»
theorem version : site.anchor = { key := "CA:55083@RTC55083.19924071", digest := "a46f18ef7dde103724c42e5698575eec3a801092b30c4813968c99c662f6d23b" } := rfl
def input : site.rule.Facts := { request := { account := TaxLaw.CheckCalifornia.Account.feeCollection, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.other, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }, noticeIssuedDay := 100, filedDay := 132, oralHearingRequestedInPetition := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustReconsider := true, grantOralHearingWithTimeAndPlaceNoticeDays := some 10, evidenceAndArgumentBeforeBoardOrRepresentative := false, notifyCommissionerToo := false, expresslyWritten := false, noticeMethodUnderRTC := none, mayContinueIfNecessary := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:55083@RTC55083.19924071»
theorem «CA:55083@RTC55083.19924071» : Checked TaxLaw.StatutoryCases.«CA:55083@RTC55083.19924071» Registered.positions5361 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:55083@RTC55083.19924071».rule.agrees⟩

namespace «CA:55085@RTC55085.19924071»
def site := TaxLaw.StatutoryCases.«CA:55085@RTC55085.19924071»
theorem version : site.anchor = { key := "CA:55085@RTC55085.19924071", digest := "52d6bb402d32435d2dee5b5339ac042f4f68cdaa4718bcb20fe6236b2f75260a" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.feeCollection, orderOrDecisionOnRedetermination := true, insuranceDeficiencyAssessment := false, addressedToPetitioner := true, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, notice := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 100 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { statutoryFinalityDay := 130, thisSectionMakesResultingAssessmentPayableThen := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:55085@RTC55085.19924071»
theorem «CA:55085@RTC55085.19924071» : Checked TaxLaw.StatutoryCases.«CA:55085@RTC55085.19924071» Registered.positions5363 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:55085@RTC55085.19924071».rule.agrees⟩

namespace «CA:55086@RTC55086.19924071»
def site := TaxLaw.StatutoryCases.«CA:55086@RTC55086.19924071»
theorem version : site.anchor = { key := "CA:55086@RTC55086.19924071", digest := "5fee82483d060d225aea9835fa59b155230fd9337787d52f9083794690aceb18" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.feeCollection, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, finalDay := 130, consecutiveHolidaysStartingOnFinalDay := 2, principalCents := 50000, paidOrCreditedToPrincipal := [(132, 20000), (133, 30000)], asOfEndOfDay := 140 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { determinationDueInFullOnFinalityDay := 130, lastTimelyPaymentDay := 132, addedPenaltyTenthsOfCent := 30000, remittanceAndCopy := TaxLaw.CheckCalifornia.NoticeRemittance.noAdditionalDirectionHere }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:55086@RTC55086.19924071»
theorem «CA:55086@RTC55086.19924071» : Checked TaxLaw.StatutoryCases.«CA:55086@RTC55086.19924071» Registered.positions5364 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:55086@RTC55086.19924071».rule.agrees⟩

namespace «CA:55087@RTC55087.2024499115»
def site := TaxLaw.StatutoryCases.«CA:55087@RTC55087.2024499115»
theorem version : site.anchor = { key := "CA:55087@RTC55087.2024499115", digest := "eadde8bf05c514ddc20ed0ff150ccef47cf29429a97941a0ed66dbb12c729921" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.feeCollection, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.redeterminationArticle, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:55087@RTC55087.2024499115»
theorem «CA:55087@RTC55087.2024499115» : Checked TaxLaw.StatutoryCases.«CA:55087@RTC55087.2024499115» Registered.positions5365 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:55087@RTC55087.2024499115».rule.agrees⟩

namespace «CA:55208@RTC55208.1996100316»
def site := TaxLaw.StatutoryCases.«CA:55208@RTC55208.1996100316»
theorem version : site.anchor = { key := "CA:55208@RTC55208.1996100316", digest := "146d3bbbe658e3d0cb58f904cbe8676c943ce9a152d1bc5b4b1ff977e5e2b7c3" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.feeCollection, debtorIsPartnership := true, writtenAgreement := true, titleToAllBusinessAssetsInPartnershipNameRequired := true, applicantFurnishedToAgencyAt := TaxLaw.CheckCalifornia.FurnishedAt.sellerPermitApplication }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.FirmProtection.preserveCorporations16307cAndD)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:55208@RTC55208.1996100316»
theorem «CA:55208@RTC55208.1996100316» : Checked TaxLaw.StatutoryCases.«CA:55208@RTC55208.1996100316» Registered.positions5389 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:55208@RTC55208.1996100316».rule.agrees⟩

namespace «CA:55226@RTC55226.199842014»
def site := TaxLaw.StatutoryCases.«CA:55226@RTC55226.199842014»
theorem version : site.anchor = { key := "CA:55226@RTC55226.199842014", digest := "5523c148a0c670b8c19b86a2bd519915371aa82e124926e99cb5f268bfb6425b" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.feeCollection, overpaidCents := 2100, insurerOrSurplusLineBroker := true, agencyFoundIntentional := false, agencyFoundCareless := false, agencyFoundOutsideBonaFideOrderlyDischargeOfReasonablySupposedLiability := false, filedRefundClaim := true, claimantRequestedDeferral := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { allInterestOnOverpaymentForbidden := false, mayConditionDeferralOnWaiverLimitedToRequestedPeriod := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:55226@RTC55226.199842014»
theorem «CA:55226@RTC55226.199842014» : Checked TaxLaw.StatutoryCases.«CA:55226@RTC55226.199842014» Registered.positions5403 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:55226@RTC55226.199842014».rule.agrees⟩

namespace «CA:55246@RTC55246.19924071»
def site := TaxLaw.StatutoryCases.«CA:55246@RTC55246.19924071»
theorem version : site.anchor = { key := "CA:55246@RTC55246.19924071", digest := "8307adbcc5e088b234bf24ae650c50bbdb423dad112f277425da2b9b2aa26d35" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.feeCollection, judgmentForPlaintiff := true, judgmentAgainstFTB := false, rtcCauseOfAction := 0, awardedCents := 10000, status := TaxLaw.CheckCalifornia.TaxpayerStatus.normal, balances := [{ account := TaxLaw.CheckCalifornia.Account.feeCollection, category := TaxLaw.CheckCalifornia.DebtKind.fee, dueCents := 2000, payable := true }, { account := TaxLaw.CheckCalifornia.Account.feeCollection, category := TaxLaw.CheckCalifornia.DebtKind.interest, dueCents := 200, payable := true }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { creditFirstCents := 2000, refundBalanceCents := 8000, refundTo := TaxLaw.CheckCalifornia.TaxRecipient.plaintiff, thisSectionRequiresTreasurerOnControllerWarrant := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:55246@RTC55246.19924071»
theorem «CA:55246@RTC55246.19924071» : Checked TaxLaw.StatutoryCases.«CA:55246@RTC55246.19924071» Registered.positions5408 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:55246@RTC55246.19924071».rule.agrees⟩

namespace «CA:55248@RTC55248.19924071»
def site := TaxLaw.StatutoryCases.«CA:55248@RTC55248.19924071»
theorem version : site.anchor = { key := "CA:55248@RTC55248.19924071", digest := "eb22b0272a15b0e139fb87738084d50f8ae10605b28ec913d0026d6737920b18" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.feeCollection, defendant := TaxLaw.CheckCalifornia.DefendantAuthority.taxAgency, recoveryOfPaidItem := some (TaxLaw.CheckCalifornia.PaidItem.fee), rtcCauseOfAction := 0, payerId := 1, broughtById := 2, inNameOfId := 2, assignments := [{ assigneeId := 2, acquiredUnderlyingBusiness := false, succeededToInterestByAcquisition := false }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { assigneeBar := true, separateOtherPayerBar := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:55248@RTC55248.19924071»
theorem «CA:55248@RTC55248.19924071» : Checked TaxLaw.StatutoryCases.«CA:55248@RTC55248.19924071» Registered.positions5410 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:55248@RTC55248.19924071».rule.agrees⟩

namespace «CA:55262@RTC55262.199860953»
def site := TaxLaw.StatutoryCases.«CA:55262@RTC55262.199860953»
theorem version : site.anchor = { key := "CA:55262@RTC55262.199860953", digest := "a209ed9c03beae9b970cb7df35d5be29937aa114580d0a828be1df7a5c6f748e" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.feeCollection, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.CourtEffect.courtMayOrderVenueChange)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:55262@RTC55262.199860953»
theorem «CA:55262@RTC55262.199860953» : Checked TaxLaw.StatutoryCases.«CA:55262@RTC55262.199860953» Registered.positions5413 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:55262@RTC55262.199860953».rule.agrees⟩

namespace «CA:55304@RTC55304.19924071»
def site := TaxLaw.StatutoryCases.«CA:55304@RTC55304.19924071»
theorem version : site.anchor = { key := "CA:55304@RTC55304.19924071", digest := "84f83f2cb2275d3ba90b4a5b81831ba7a0e397737f85d0b045a366f6181dcef2" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.feeCollection, noticeRequiredInPart := true, partProvidesForMailOrService := true, specificMethodOtherwiseRequired := false, administrativeOrCourtProceeding := true, certifyingParty := TaxLaw.CheckCalifornia.Officer.agencyEmployee, methodStatedOnCertificate := TaxLaw.CheckCalifornia.Delivery.mail }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { primaFacieProofOfFactAndRegularity := true, mayMailOrServePersonallyLikeDeficiencyNotice := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:55304@RTC55304.19924071»
theorem «CA:55304@RTC55304.19924071» : Checked TaxLaw.StatutoryCases.«CA:55304@RTC55304.19924071» Registered.positions5419 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:55304@RTC55304.19924071».rule.agrees⟩

namespace «CA:55306.1@RTC55306.1.201410552»
def site := TaxLaw.StatutoryCases.«CA:55306.1@RTC55306.1.201410552»
theorem version : site.anchor = { key := "CA:55306.1@RTC55306.1.201410552", digest := "c98606ad7b3133043c06862ebd4e82695f9d79f654028274240b60a1b7ab67e0" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.feeCollection, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, charge := TaxLaw.CheckCalifornia.AuditCharge.requiredToPayFeeCollectedUnderPart, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:55306.1@RTC55306.1.201410552»
theorem «CA:55306.1@RTC55306.1.201410552» : Checked TaxLaw.StatutoryCases.«CA:55306.1@RTC55306.1.201410552» Registered.positions5421 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:55306.1@RTC55306.1.201410552».rule.agrees⟩

namespace «CA:55306.2@RTC55306.2.201410553»
def site := TaxLaw.StatutoryCases.«CA:55306.2@RTC55306.2.201410553»
theorem version : site.anchor = { key := "CA:55306.2@RTC55306.2.201410553", digest := "e9ed9f55629e0592d64fc8e5895af46d18df3a6f73906a2a3062c98778b6ef7d" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.feeCollection, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, selectedByAgency := true, additionalCriteriaImposed := false, agencyIdentified := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactionsOrActivities, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionOrActivitySchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], examinedForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], madeAvailableForVerification := [TaxLaw.CheckCalifornia.AuditMaterial.computations] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { agencyMustIdentify := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactionsOrActivities, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionOrActivitySchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], participantMustReviewForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], participantMustMakeAvailable := [TaxLaw.CheckCalifornia.AuditMaterial.computations, TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], agencyRequirementsIdentified := true, examinationComplete := true, disclosureComplete := false, sameInformationRequiredInOtherAudits := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:55306.2@RTC55306.2.201410553»
theorem «CA:55306.2@RTC55306.2.201410553» : Checked TaxLaw.StatutoryCases.«CA:55306.2@RTC55306.2.201410553» Registered.positions5422 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:55306.2@RTC55306.2.201410553».rule.agrees⟩

namespace «CA:55306.3@RTC55306.3.201410554»
def site := TaxLaw.StatutoryCases.«CA:55306.3@RTC55306.3.201410554»
theorem version : site.anchor = { key := "CA:55306.3@RTC55306.3.201410554", digest := "45c0af6e27d2ac8711f08e18e47b56625c84ca5b8e498935a589421aff72cf2c" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.feeCollection, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, assertedPowerUnderRTC := 55302, requested := TaxLaw.CheckCalifornia.AuditMaterial.records }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ReservedPower.managedAuditDoesNotLimitExamination 55302)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:55306.3@RTC55306.3.201410554»
theorem «CA:55306.3@RTC55306.3.201410554» : Checked TaxLaw.StatutoryCases.«CA:55306.3@RTC55306.3.201410554» Registered.positions5423 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:55306.3@RTC55306.3.201410554».rule.agrees⟩

namespace «CA:55306.4@RTC55306.4.201410555»
def site := TaxLaw.StatutoryCases.«CA:55306.4@RTC55306.4.201410555»
theorem version : site.anchor = { key := "CA:55306.4@RTC55306.4.201410555", digest := "c836b3784145824f092f7199b887a156684370cf64b8d42e87f748bebf6bc569" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.feeCollection, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, beganManagedAudit := true, completed := true, verifiedByAgency := true, agreementVoidedByAgency := false, failedRequirementNumbers := [], periodStart := 1, periodEnd := 90, liabilityDay := 90, unpaidCents := 10000, ordinaryAnnualBasisPoints := 900, instructedPaymentStart := 95, instructedPaymentEnd := 105 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { reducedRateHalfBasisPoints := some 900, mustPayLiabilityAndInterestWithin := some (95, 105), agencyMayResumeExaminationUnderLaw := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:55306.4@RTC55306.4.201410555»
theorem «CA:55306.4@RTC55306.4.201410555» : Checked TaxLaw.StatutoryCases.«CA:55306.4@RTC55306.4.201410555» Registered.positions5424 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:55306.4@RTC55306.4.201410555».rule.agrees⟩

namespace «CA:55306@RTC55306.201410551»
def site := TaxLaw.StatutoryCases.«CA:55306@RTC55306.201410551»
theorem version : site.anchor = { key := "CA:55306@RTC55306.201410551", digest := "ead7ba49e79f885f31da951c62a17c98b83b07121a32690eabe486a9f07fa3ee" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.feeCollection, role := TaxLaw.CheckCalifornia.AuditActor.feePayer, charge := TaxLaw.CheckCalifornia.AuditCharge.requiredToPayFeeCollectedUnderPart, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:55306@RTC55306.201410551»
theorem «CA:55306@RTC55306.201410551» : Checked TaxLaw.StatutoryCases.«CA:55306@RTC55306.201410551» Registered.positions5425 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:55306@RTC55306.201410551».rule.agrees⟩

namespace «CA:5800@RTC5800.19917962»
def site := TaxLaw.StatutoryCases.«CA:5800@RTC5800.19917962»
theorem version : site.anchor = { key := "CA:5800@RTC5800.19917962", digest := "6239562bbed2836b4948907103e673c4b8ef3d03a9269c75823bdb9beefccd87" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 1, Part 13", designation := "The Manufactured Home Property Tax Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:5800@RTC5800.19917962»
theorem «CA:5800@RTC5800.19917962» : Checked TaxLaw.StatutoryCases.«CA:5800@RTC5800.19917962» Registered.positions5490 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:5800@RTC5800.19917962».rule.agrees⟩

namespace «CA:5900@RTC5900.199338710»
def site := TaxLaw.StatutoryCases.«CA:5900@RTC5900.199338710»
theorem version : site.anchor = { key := "CA:5900@RTC5900.199338710", digest := "00ae55a507ad28a767c5e8c7ad139233dc74cbf9f7bdaafe00d3caefe5415bd7" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 1, Part 14", designation := "The Morgan Property Taxpayers’ Bill of Rights" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:5900@RTC5900.199338710»
theorem «CA:5900@RTC5900.199338710» : Checked TaxLaw.StatutoryCases.«CA:5900@RTC5900.199338710» Registered.positions5509 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:5900@RTC5900.199338710».rule.agrees⟩

namespace «CA:60001@RTC60001.199491217»
def site := TaxLaw.StatutoryCases.«CA:60001@RTC60001.199491217»
theorem version : site.anchor = { key := "CA:60001@RTC60001.199491217", digest := "a8f930c09c044e1fe367feb03bfba9f290ce063a429cc1ae86e2c16c03ddff02" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 31", designation := "Diesel Fuel Tax Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60001@RTC60001.199491217»
theorem «CA:60001@RTC60001.199491217» : Checked TaxLaw.StatutoryCases.«CA:60001@RTC60001.199491217» Registered.positions5522 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60001@RTC60001.199491217».rule.agrees⟩

namespace «CA:6001@RTC6001.194136»
def site := TaxLaw.StatutoryCases.«CA:6001@RTC6001.194136»
theorem version : site.anchor = { key := "CA:6001@RTC6001.194136", digest := "48790468a7b11a6ddc0e8efe5e78f46b73c5dc930527741d4fd4370165c389dc" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 1", designation := "Sales and Use Tax Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6001@RTC6001.194136»
theorem «CA:6001@RTC6001.194136» : Checked TaxLaw.StatutoryCases.«CA:6001@RTC6001.194136» Registered.positions5541 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6001@RTC6001.194136».rule.agrees⟩

namespace «CA:6005@RTC6005.1994120046»
def site := TaxLaw.StatutoryCases.«CA:6005@RTC6005.1994120046»
theorem version : site.anchor = { key := "CA:6005@RTC6005.1994120046", digest := "7621651416feb8032d6fb07b22e77c86309bddbf55351185245a91f374123ff1" } := rfl
def input : site.rule.Facts := TaxLaw.GoodsLaw.Person.residual true
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary true
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6005@RTC6005.1994120046»
theorem «CA:6005@RTC6005.1994120046» : Checked TaxLaw.StatutoryCases.«CA:6005@RTC6005.1994120046» Registered.positions5586 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6005@RTC6005.1994120046».rule.agrees⟩

namespace «CA:6006.1@RTC6006.1.19652»
def site := TaxLaw.StatutoryCases.«CA:6006.1@RTC6006.1.19652»
theorem version : site.anchor = { key := "CA:6006.1@RTC6006.1.19652", digest := "9bc9db80e5797d0f1b8d95ad002d477e121cf83ff8525746556a61879a2b6050" } := rfl
def input : site.rule.Facts := { possessionByLesseeOrDesignee := true, duringTerm := true, propertyHere := true, deliveredElsewhere := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary true
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6006.1@RTC6006.1.19652»
theorem «CA:6006.1@RTC6006.1.19652» : Checked TaxLaw.StatutoryCases.«CA:6006.1@RTC6006.1.19652» Registered.positions5587 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6006.1@RTC6006.1.19652».rule.agrees⟩

namespace «CA:6006.3@RTC6006.3.19868251»
def site := TaxLaw.StatutoryCases.«CA:6006.3@RTC6006.3.19868251»
theorem version : site.anchor = { key := "CA:6006.3@RTC6006.3.19868251", digest := "9a3ed4f94657787b3aa73f4cc4ff2d5e317e0f1088e68d6c75cc4145efe3abe9" } := rfl
def input : site.rule.Facts := { chargesCentsForOneAgreement := [1400, 600], durationMinutes := 10, onlyAtGrantorsPremisesOrBusiness := true, fixedTerm := false, stateOrLocalBodySubjectToAppropriations := false, titleAtCompletionOrNominalOption := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.Leases.Form.lease)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6006.3@RTC6006.3.19868251»
theorem «CA:6006.3@RTC6006.3.19868251» : Checked TaxLaw.StatutoryCases.«CA:6006.3@RTC6006.3.19868251» Registered.positions5588 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6006.3@RTC6006.3.19868251».rule.agrees⟩

namespace «CA:6006.6@RTC6006.6.19571482»
def site := TaxLaw.StatutoryCases.«CA:6006.6@RTC6006.6.19571482»
theorem version : site.anchor = { key := "CA:6006.6@RTC6006.6.19571482", digest := "1fad553427a37f58fe454ea202e33a10768195cfe49967ea5372dd0085dd4866" } := rfl
def input : site.rule.Facts := { soldGoodsToSuccessfulBidder := true, understandingAtSaleOfNoDelivery := false, understandingAtSaleOfRepayment := true, successfulBid := 32000 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (some 32000)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6006.6@RTC6006.6.19571482»
theorem «CA:6006.6@RTC6006.6.19571482» : Checked TaxLaw.StatutoryCases.«CA:6006.6@RTC6006.6.19571482» Registered.positions5590 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6006.6@RTC6006.6.19571482».rule.agrees⟩

namespace «CA:6006@RTC6006.19879153»
def site := TaxLaw.StatutoryCases.«CA:6006@RTC6006.19879153»
theorem version : site.anchor = { key := "CA:6006@RTC6006.19879153", digest := "1e62cc7ff742b935c9123aecb4bf4b258f932bf061e9dd1fb88eeb8341373a8f" } := rfl
def input : site.rule.Facts := { property := { personalProperty := true, perceptible := [TaxLaw.GoodsLaw.Sense.seen, TaxLaw.GoodsLaw.Sense.felt] }, consideration := true, statutoryGrounds := [TaxLaw.Leases.Event.workForConsumerWithSuppliedMaterials false false] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary true
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6006@RTC6006.19879153»
theorem «CA:6006@RTC6006.19879153» : Checked TaxLaw.StatutoryCases.«CA:6006@RTC6006.19879153» Registered.positions5596 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6006@RTC6006.19879153».rule.agrees⟩

namespace «CA:6006@RTC6006.2026232»
def site := TaxLaw.StatutoryCases.«CA:6006@RTC6006.2026232»
theorem version : site.anchor = { key := "CA:6006@RTC6006.2026232", digest := "e4fd3a582424cb1bb3dbca0c6bf4a77514e133e31b980e5c692458207487e9bb" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6006@RTC6006.2026232»
theorem «CA:6006@RTC6006.2026232» : Checked TaxLaw.StatutoryCases.«CA:6006@RTC6006.2026232» Registered.positions5597 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6006@RTC6006.2026232».rule.agrees⟩

namespace «CA:6007.5@RTC6007.5.1955795»
def site := TaxLaw.StatutoryCases.«CA:6007.5@RTC6007.5.1955795»
theorem version : site.anchor = { key := "CA:6007.5@RTC6007.5.1955795", digest := "2fa9949d03a0acf093696727abc07a25d0a1f44beeb1281812e3563453897532" } := rfl
def input : site.rule.Facts := { property := { nature := { personalProperty := true, perceptible := [TaxLaw.GoodsLaw.Sense.seen, TaxLaw.GoodsLaw.Sense.felt] }, leasedFixture := false, breachOrTerminationRemovalRight := false, sameLessorOfRealty := false, infrastructure := TaxLaw.CheckCorporate.Infrastructure.other }, day := { year := 2025, month := 2, day := 20 }, physicalLocationWhenTransferred := { insideExteriorLimits := true, federalOwnershipOrCession := false }, consideration := true, grounds := [TaxLaw.Leases.Event.titleExchangeBarter], auctionTerms := none, chemicalToiletLease := false, deliveryByOwnerFormerOwnerFactorOrAgentToConsumerOrForRedelivery := false, sellingRetailerNotDoingBusinessHere := false, retailPriceCents := 3200, forResaleAsTangibleInOrdinaryBusiness := true, contractorOrSubcontractorToUSForRealImprovementInCA := false, claims := { onGoodsOrConnected := TaxLaw.GoodsLaw.Label.illicit2318, sellerConvictedOfQualifyingOffense := some { year := 2025, month := 2, day := 20 }, purchaserConvictedOfQualifyingOffense := some { year := 2025, month := 2, day := 19 } }, activity := { purpose := TaxLaw.GoodsLaw.Purpose.forLaterTransportSolelyOutside, purchasedFromRetailer := true, retainedHere := true, ownerActsOnRightHere := true, lesseeHasPossessionOrExercisesRightHere := false, forSaleRegularCourse := true, actualSaleInRegularCourse := false } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { retail := true, storage := false, useHere := false, delivererAccountsFor := none, federalConstructionIncluded := false, mailSellerBy := some { year := 2026, month := 3, day := 31 }, mailBuyerBy := none, exceptionToSpecifiedConsumerLawBarForSeller := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6007.5@RTC6007.5.1955795»
theorem «CA:6007.5@RTC6007.5.1955795» : Checked TaxLaw.StatutoryCases.«CA:6007.5@RTC6007.5.1955795» Registered.positions5598 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6007.5@RTC6007.5.1955795».rule.agrees⟩

namespace «CA:6007@RTC6007.20154272»
def site := TaxLaw.StatutoryCases.«CA:6007@RTC6007.20154272»
theorem version : site.anchor = { key := "CA:6007@RTC6007.20154272", digest := "6b2c5be4b8186b796b03c50e96542f6f454e3f044921b7ab70f445851660cd8f" } := rfl
def input : site.rule.Facts := { property := { nature := { personalProperty := true, perceptible := [TaxLaw.GoodsLaw.Sense.seen, TaxLaw.GoodsLaw.Sense.felt] }, leasedFixture := false, breachOrTerminationRemovalRight := false, sameLessorOfRealty := false, infrastructure := TaxLaw.CheckCorporate.Infrastructure.other }, day := { year := 2025, month := 2, day := 20 }, physicalLocationWhenTransferred := { insideExteriorLimits := true, federalOwnershipOrCession := false }, consideration := true, grounds := [TaxLaw.Leases.Event.titleExchangeBarter], auctionTerms := none, chemicalToiletLease := false, deliveryByOwnerFormerOwnerFactorOrAgentToConsumerOrForRedelivery := false, sellingRetailerNotDoingBusinessHere := false, retailPriceCents := 3200, forResaleAsTangibleInOrdinaryBusiness := true, contractorOrSubcontractorToUSForRealImprovementInCA := false, claims := { onGoodsOrConnected := TaxLaw.GoodsLaw.Label.illicit2318, sellerConvictedOfQualifyingOffense := some { year := 2025, month := 2, day := 20 }, purchaserConvictedOfQualifyingOffense := some { year := 2025, month := 2, day := 19 } }, activity := { purpose := TaxLaw.GoodsLaw.Purpose.forLaterTransportSolelyOutside, purchasedFromRetailer := true, retainedHere := true, ownerActsOnRightHere := true, lesseeHasPossessionOrExercisesRightHere := false, forSaleRegularCourse := true, actualSaleInRegularCourse := false } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { retail := true, storage := false, useHere := false, delivererAccountsFor := none, federalConstructionIncluded := false, mailSellerBy := some { year := 2026, month := 3, day := 31 }, mailBuyerBy := none, exceptionToSpecifiedConsumerLawBarForSeller := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6007@RTC6007.20154272»
theorem «CA:6007@RTC6007.20154272» : Checked TaxLaw.StatutoryCases.«CA:6007@RTC6007.20154272» Registered.positions5599 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6007@RTC6007.20154272».rule.agrees⟩

namespace «CA:6008@RTC6008.194136»
def site := TaxLaw.StatutoryCases.«CA:6008@RTC6008.194136»
theorem version : site.anchor = { key := "CA:6008@RTC6008.194136", digest := "761972cf7b35ff29ff9ac783d15def060f1c736b26365b31cddbf42777b29f6a" } := rfl
def input : site.rule.Facts := { property := { nature := { personalProperty := true, perceptible := [TaxLaw.GoodsLaw.Sense.seen, TaxLaw.GoodsLaw.Sense.felt] }, leasedFixture := false, breachOrTerminationRemovalRight := false, sameLessorOfRealty := false, infrastructure := TaxLaw.CheckCorporate.Infrastructure.other }, day := { year := 2025, month := 2, day := 20 }, physicalLocationWhenTransferred := { insideExteriorLimits := true, federalOwnershipOrCession := false }, consideration := true, grounds := [TaxLaw.Leases.Event.titleExchangeBarter], auctionTerms := none, chemicalToiletLease := false, deliveryByOwnerFormerOwnerFactorOrAgentToConsumerOrForRedelivery := false, sellingRetailerNotDoingBusinessHere := false, retailPriceCents := 3200, forResaleAsTangibleInOrdinaryBusiness := true, contractorOrSubcontractorToUSForRealImprovementInCA := false, claims := { onGoodsOrConnected := TaxLaw.GoodsLaw.Label.illicit2318, sellerConvictedOfQualifyingOffense := some { year := 2025, month := 2, day := 20 }, purchaserConvictedOfQualifyingOffense := some { year := 2025, month := 2, day := 19 } }, activity := { purpose := TaxLaw.GoodsLaw.Purpose.forLaterTransportSolelyOutside, purchasedFromRetailer := true, retainedHere := true, ownerActsOnRightHere := true, lesseeHasPossessionOrExercisesRightHere := false, forSaleRegularCourse := true, actualSaleInRegularCourse := false } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { retail := true, storage := false, useHere := false, delivererAccountsFor := none, federalConstructionIncluded := false, mailSellerBy := some { year := 2026, month := 3, day := 31 }, mailBuyerBy := none, exceptionToSpecifiedConsumerLawBarForSeller := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6008@RTC6008.194136»
theorem «CA:6008@RTC6008.194136» : Checked TaxLaw.StatutoryCases.«CA:6008@RTC6008.194136» Registered.positions5600 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6008@RTC6008.194136».rule.agrees⟩

namespace «CA:6009.1@RTC6009.1.19805461»
def site := TaxLaw.StatutoryCases.«CA:6009.1@RTC6009.1.19805461»
theorem version : site.anchor = { key := "CA:6009.1@RTC6009.1.19805461", digest := "de44cbdabc913399fac17559dcf785e009e53c675a50823bfea44aeaad9e4015" } := rfl
def input : site.rule.Facts := { property := { nature := { personalProperty := true, perceptible := [TaxLaw.GoodsLaw.Sense.seen, TaxLaw.GoodsLaw.Sense.felt] }, leasedFixture := false, breachOrTerminationRemovalRight := false, sameLessorOfRealty := false, infrastructure := TaxLaw.CheckCorporate.Infrastructure.other }, day := { year := 2025, month := 2, day := 20 }, physicalLocationWhenTransferred := { insideExteriorLimits := true, federalOwnershipOrCession := false }, consideration := true, grounds := [TaxLaw.Leases.Event.titleExchangeBarter], auctionTerms := none, chemicalToiletLease := false, deliveryByOwnerFormerOwnerFactorOrAgentToConsumerOrForRedelivery := false, sellingRetailerNotDoingBusinessHere := false, retailPriceCents := 3200, forResaleAsTangibleInOrdinaryBusiness := true, contractorOrSubcontractorToUSForRealImprovementInCA := false, claims := { onGoodsOrConnected := TaxLaw.GoodsLaw.Label.illicit2318, sellerConvictedOfQualifyingOffense := some { year := 2025, month := 2, day := 20 }, purchaserConvictedOfQualifyingOffense := some { year := 2025, month := 2, day := 19 } }, activity := { purpose := TaxLaw.GoodsLaw.Purpose.forLaterTransportSolelyOutside, purchasedFromRetailer := true, retainedHere := true, ownerActsOnRightHere := true, lesseeHasPossessionOrExercisesRightHere := false, forSaleRegularCourse := true, actualSaleInRegularCourse := false } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { retail := true, storage := false, useHere := false, delivererAccountsFor := none, federalConstructionIncluded := false, mailSellerBy := some { year := 2026, month := 3, day := 31 }, mailBuyerBy := none, exceptionToSpecifiedConsumerLawBarForSeller := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6009.1@RTC6009.1.19805461»
theorem «CA:6009.1@RTC6009.1.19805461» : Checked TaxLaw.StatutoryCases.«CA:6009.1@RTC6009.1.19805461» Registered.positions5601 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6009.1@RTC6009.1.19805461».rule.agrees⟩

namespace «CA:6009.2@RTC6009.2.20154273»
def site := TaxLaw.StatutoryCases.«CA:6009.2@RTC6009.2.20154273»
theorem version : site.anchor = { key := "CA:6009.2@RTC6009.2.20154273", digest := "db5a7ab5a5b5d3c41236095135beef0ad9ab955adcc9e06b68e343c7d08dd777" } := rfl
def input : site.rule.Facts := { property := { nature := { personalProperty := true, perceptible := [TaxLaw.GoodsLaw.Sense.seen, TaxLaw.GoodsLaw.Sense.felt] }, leasedFixture := false, breachOrTerminationRemovalRight := false, sameLessorOfRealty := false, infrastructure := TaxLaw.CheckCorporate.Infrastructure.other }, day := { year := 2025, month := 2, day := 20 }, physicalLocationWhenTransferred := { insideExteriorLimits := true, federalOwnershipOrCession := false }, consideration := true, grounds := [TaxLaw.Leases.Event.titleExchangeBarter], auctionTerms := none, chemicalToiletLease := false, deliveryByOwnerFormerOwnerFactorOrAgentToConsumerOrForRedelivery := false, sellingRetailerNotDoingBusinessHere := false, retailPriceCents := 3200, forResaleAsTangibleInOrdinaryBusiness := true, contractorOrSubcontractorToUSForRealImprovementInCA := false, claims := { onGoodsOrConnected := TaxLaw.GoodsLaw.Label.illicit2318, sellerConvictedOfQualifyingOffense := some { year := 2025, month := 2, day := 20 }, purchaserConvictedOfQualifyingOffense := some { year := 2025, month := 2, day := 19 } }, activity := { purpose := TaxLaw.GoodsLaw.Purpose.forLaterTransportSolelyOutside, purchasedFromRetailer := true, retainedHere := true, ownerActsOnRightHere := true, lesseeHasPossessionOrExercisesRightHere := false, forSaleRegularCourse := true, actualSaleInRegularCourse := false } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { retail := true, storage := false, useHere := false, delivererAccountsFor := none, federalConstructionIncluded := false, mailSellerBy := some { year := 2026, month := 3, day := 31 }, mailBuyerBy := none, exceptionToSpecifiedConsumerLawBarForSeller := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6009.2@RTC6009.2.20154273»
theorem «CA:6009.2@RTC6009.2.20154273» : Checked TaxLaw.StatutoryCases.«CA:6009.2@RTC6009.2.20154273» Registered.positions5602 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6009.2@RTC6009.2.20154273».rule.agrees⟩

namespace «CA:6009.5@RTC6009.5.2026234»
def site := TaxLaw.StatutoryCases.«CA:6009.5@RTC6009.5.2026234»
theorem version : site.anchor = { key := "CA:6009.5@RTC6009.5.2026234", digest := "c533c09f955911571739b47c59b5f963e266cc87c78693e47e1935e1a7b04b7b" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6009.5@RTC6009.5.2026234»
theorem «CA:6009.5@RTC6009.5.2026234» : Checked TaxLaw.StatutoryCases.«CA:6009.5@RTC6009.5.2026234» Registered.positions5603 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6009.5@RTC6009.5.2026234».rule.agrees⟩

namespace «CA:6009@RTC6009.19652»
def site := TaxLaw.StatutoryCases.«CA:6009@RTC6009.19652»
theorem version : site.anchor = { key := "CA:6009@RTC6009.19652", digest := "0c4461e5889e35e983449f7c555886ee00a9a75433d11cdebeb56470a16d4e2c" } := rfl
def input : site.rule.Facts := { property := { nature := { personalProperty := true, perceptible := [TaxLaw.GoodsLaw.Sense.seen, TaxLaw.GoodsLaw.Sense.felt] }, leasedFixture := false, breachOrTerminationRemovalRight := false, sameLessorOfRealty := false, infrastructure := TaxLaw.CheckCorporate.Infrastructure.other }, day := { year := 2025, month := 2, day := 20 }, physicalLocationWhenTransferred := { insideExteriorLimits := true, federalOwnershipOrCession := false }, consideration := true, grounds := [TaxLaw.Leases.Event.titleExchangeBarter], auctionTerms := none, chemicalToiletLease := false, deliveryByOwnerFormerOwnerFactorOrAgentToConsumerOrForRedelivery := false, sellingRetailerNotDoingBusinessHere := false, retailPriceCents := 3200, forResaleAsTangibleInOrdinaryBusiness := true, contractorOrSubcontractorToUSForRealImprovementInCA := false, claims := { onGoodsOrConnected := TaxLaw.GoodsLaw.Label.illicit2318, sellerConvictedOfQualifyingOffense := some { year := 2025, month := 2, day := 20 }, purchaserConvictedOfQualifyingOffense := some { year := 2025, month := 2, day := 19 } }, activity := { purpose := TaxLaw.GoodsLaw.Purpose.forLaterTransportSolelyOutside, purchasedFromRetailer := true, retainedHere := true, ownerActsOnRightHere := true, lesseeHasPossessionOrExercisesRightHere := false, forSaleRegularCourse := true, actualSaleInRegularCourse := false } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { retail := true, storage := false, useHere := false, delivererAccountsFor := none, federalConstructionIncluded := false, mailSellerBy := some { year := 2026, month := 3, day := 31 }, mailBuyerBy := none, exceptionToSpecifiedConsumerLawBarForSeller := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6009@RTC6009.19652»
theorem «CA:6009@RTC6009.19652» : Checked TaxLaw.StatutoryCases.«CA:6009@RTC6009.19652» Registered.positions5604 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6009@RTC6009.19652».rule.agrees⟩

namespace «CA:6009@RTC6009.2026233»
def site := TaxLaw.StatutoryCases.«CA:6009@RTC6009.2026233»
theorem version : site.anchor = { key := "CA:6009@RTC6009.2026233", digest := "2d14be60fb23d169af51dc96d349dac64409ec09e43c5269c2239be967114599" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6009@RTC6009.2026233»
theorem «CA:6009@RTC6009.2026233» : Checked TaxLaw.StatutoryCases.«CA:6009@RTC6009.2026233» Registered.positions5605 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6009@RTC6009.2026233».rule.agrees⟩

namespace «CA:6010.1@RTC6010.1.19652»
def site := TaxLaw.StatutoryCases.«CA:6010.1@RTC6010.1.19652»
theorem version : site.anchor = { key := "CA:6010.1@RTC6010.1.19652", digest := "7796c20a0693e8655e87c230674a812589af8dbdf90db7acfb92a70f236d220d" } := rfl
def input : site.rule.Facts := { possessionByLesseeOrDesignee := true, duringTerm := true, propertyHere := true, deliveredElsewhere := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary true
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6010.1@RTC6010.1.19652»
theorem «CA:6010.1@RTC6010.1.19652» : Checked TaxLaw.StatutoryCases.«CA:6010.1@RTC6010.1.19652» Registered.positions5609 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6010.1@RTC6010.1.19652».rule.agrees⟩

namespace «CA:6010.5.1@RTC6010.5.1.2026237»
def site := TaxLaw.StatutoryCases.«CA:6010.5.1@RTC6010.5.1.2026237»
theorem version : site.anchor = { key := "CA:6010.5.1@RTC6010.5.1.2026237", digest := "89312fdd2cad7cd13b0e78983865263b29787b58de14497ba04107d61de4ed8b" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6010.5.1@RTC6010.5.1.2026237»
theorem «CA:6010.5.1@RTC6010.5.1.2026237» : Checked TaxLaw.StatutoryCases.«CA:6010.5.1@RTC6010.5.1.2026237» Registered.positions5614 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6010.5.1@RTC6010.5.1.2026237».rule.agrees⟩

namespace «CA:6010.5@RTC6010.5.19651960»
def site := TaxLaw.StatutoryCases.«CA:6010.5@RTC6010.5.19651960»
theorem version : site.anchor = { key := "CA:6010.5@RTC6010.5.19651960", digest := "db14de89b13125e30f88bf53280a94fa7a213e72e5ea7cf1d43be11e813c07ad" } := rfl
def input : site.rule.Facts := { goods := { nature := { personalProperty := true, perceptible := [TaxLaw.GoodsLaw.Sense.seen, TaxLaw.GoodsLaw.Sense.felt] }, leasedFixture := false, breachOrTerminationRemovalRight := false, sameLessorOfRealty := false, infrastructure := TaxLaw.CheckCorporate.Infrastructure.other }, propertyAtTimeOfAct := some "Sacramento", inStateAtTimeOfAct := { insideExteriorLimits := true, federalOwnershipOrCession := false } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { placeOfSaleOrPurchase := "Sacramento", inCalifornia := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6010.5@RTC6010.5.19651960»
theorem «CA:6010.5@RTC6010.5.19651960» : Checked TaxLaw.StatutoryCases.«CA:6010.5@RTC6010.5.19651960» Registered.positions5616 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6010.5@RTC6010.5.19651960».rule.agrees⟩

namespace «CA:6010.5@RTC6010.5.2026236»
def site := TaxLaw.StatutoryCases.«CA:6010.5@RTC6010.5.2026236»
theorem version : site.anchor = { key := "CA:6010.5@RTC6010.5.2026236", digest := "56a71fbf5f266e05aec7515a7b8b2042fa16eab1daa5439fcff1103b3f996e91" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6010.5@RTC6010.5.2026236»
theorem «CA:6010.5@RTC6010.5.2026236» : Checked TaxLaw.StatutoryCases.«CA:6010.5@RTC6010.5.2026236» Registered.positions5617 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6010.5@RTC6010.5.2026236».rule.agrees⟩

namespace «CA:6010.7@RTC6010.7.19781211»
def site := TaxLaw.StatutoryCases.«CA:6010.7@RTC6010.7.19781211»
theorem version : site.anchor = { key := "CA:6010.7@RTC6010.7.19781211", digest := "234b433c2d7d49c60fd9cab731d1e4fa37906bfb433325775a1e92ab97ed2fcd" } := rfl
def input : site.rule.Facts := { leaseOfChemicalToiletUnit := true, originalTaxPaid := true, sameForm := true, rentCents := 25000 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (some 25000)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6010.7@RTC6010.7.19781211»
theorem «CA:6010.7@RTC6010.7.19781211» : Checked TaxLaw.StatutoryCases.«CA:6010.7@RTC6010.7.19781211» Registered.positions5620 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6010.7@RTC6010.7.19781211».rule.agrees⟩

namespace «CA:6010.9@RTC6010.9.2026238»
def site := TaxLaw.StatutoryCases.«CA:6010.9@RTC6010.9.2026238»
theorem version : site.anchor = { key := "CA:6010.9@RTC6010.9.2026238", digest := "4578a531130a9ae431be36ae116852605f7e5c7c6d5853966d888c16ae4eff35" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6010.9@RTC6010.9.2026238»
theorem «CA:6010.9@RTC6010.9.2026238» : Checked TaxLaw.StatutoryCases.«CA:6010.9@RTC6010.9.2026238» Registered.positions5624 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6010.9@RTC6010.9.2026238».rule.agrees⟩

namespace «CA:6010@RTC6010.19879154»
def site := TaxLaw.StatutoryCases.«CA:6010@RTC6010.19879154»
theorem version : site.anchor = { key := "CA:6010@RTC6010.19879154", digest := "88cba532ba6ae811392091f060a26ec117ad1e4dbde93fb52da9f0ec3ea84308" } := rfl
def input : site.rule.Facts := { property := { personalProperty := true, perceptible := [TaxLaw.GoodsLaw.Sense.seen, TaxLaw.GoodsLaw.Sense.felt] }, consideration := true, statutoryGrounds := [TaxLaw.Leases.Event.workForConsumerWithSuppliedMaterials false false] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary false
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6010@RTC6010.19879154»
theorem «CA:6010@RTC6010.19879154» : Checked TaxLaw.StatutoryCases.«CA:6010@RTC6010.19879154» Registered.positions5636 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6010@RTC6010.19879154».rule.agrees⟩

namespace «CA:6010@RTC6010.2026235»
def site := TaxLaw.StatutoryCases.«CA:6010@RTC6010.2026235»
theorem version : site.anchor = { key := "CA:6010@RTC6010.2026235", digest := "8c42a0ee9cc988cd6d61eaf52e01866f7b09136ee42a4db6cfc3b3f385a98ae6" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6010@RTC6010.2026235»
theorem «CA:6010@RTC6010.2026235» : Checked TaxLaw.StatutoryCases.«CA:6010@RTC6010.2026235» Registered.positions5637 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6010@RTC6010.2026235».rule.agrees⟩

namespace «CA:6013@RTC6013.194136»
def site := TaxLaw.StatutoryCases.«CA:6013@RTC6013.194136»
theorem version : site.anchor = { key := "CA:6013@RTC6013.194136", digest := "86348087a6638183ebbdd6d23136a3a7acc5c038479f7f9e2c33ee95d21458ef" } := rfl
def input : site.rule.Facts := { actor := TaxLaw.GoodsLaw.Person.individual, engagedInOrCausedByActor := true, directOrIndirectGainBenefitAdvantage := true, sells := true, object := { personalProperty := true, perceptible := [TaxLaw.GoodsLaw.Sense.seen, TaxLaw.GoodsLaw.Sense.felt] }, kindWouldBeIncludedIfRetailed := true, soldRetailOrSuitable := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary true
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6013@RTC6013.194136»
theorem «CA:6013@RTC6013.194136» : Checked TaxLaw.StatutoryCases.«CA:6013@RTC6013.194136» Registered.positions5666 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6013@RTC6013.194136».rule.agrees⟩

namespace «CA:6014@RTC6014.19831841»
def site := TaxLaw.StatutoryCases.«CA:6014@RTC6014.19831841»
theorem version : site.anchor = { key := "CA:6014@RTC6014.19831841", digest := "4dc9d015add5a74da6213c60287ea463c55c5f63d18ff3acf61312fb3ecc2b7c" } := rfl
def input : site.rule.Facts := { actor := TaxLaw.GoodsLaw.Person.individual, engagedInOrCausedByActor := true, directOrIndirectGainBenefitAdvantage := true, sells := true, object := { personalProperty := true, perceptible := [TaxLaw.GoodsLaw.Sense.seen, TaxLaw.GoodsLaw.Sense.felt] }, kindWouldBeIncludedIfRetailed := true, soldRetailOrSuitable := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary true
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6014@RTC6014.19831841»
theorem «CA:6014@RTC6014.19831841» : Checked TaxLaw.StatutoryCases.«CA:6014@RTC6014.19831841» Registered.positions5671 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6014@RTC6014.19831841».rule.agrees⟩

namespace «CA:6015@RTC6015.1991851»
def site := TaxLaw.StatutoryCases.«CA:6015@RTC6015.1991851»
theorem version : site.anchor = { key := "CA:6015@RTC6015.1991851", digest := "1eb0e7a476f2629e66526cd93964470559478280315619a2e520cdc0e60f9f8c" } := rfl
def input : site.rule.Facts := { work := { actor := TaxLaw.GoodsLaw.Person.individual, engagedInOrCausedByActor := true, directOrIndirectGainBenefitAdvantage := true, sells := true, object := { personalProperty := true, perceptible := [TaxLaw.GoodsLaw.Sense.seen, TaxLaw.GoodsLaw.Sense.felt] }, kindWouldBeIncludedIfRetailed := true, soldRetailOrSuitable := false }, exchange := { property := { nature := { personalProperty := true, perceptible := [TaxLaw.GoodsLaw.Sense.seen, TaxLaw.GoodsLaw.Sense.felt] }, leasedFixture := false, breachOrTerminationRemovalRight := false, sameLessorOfRealty := false, infrastructure := TaxLaw.CheckCorporate.Infrastructure.other }, day := { year := 2025, month := 2, day := 20 }, physicalLocationWhenTransferred := { insideExteriorLimits := true, federalOwnershipOrCession := false }, consideration := true, grounds := [TaxLaw.Leases.Event.titleExchangeBarter], auctionTerms := none, chemicalToiletLease := false, deliveryByOwnerFormerOwnerFactorOrAgentToConsumerOrForRedelivery := false, sellingRetailerNotDoingBusinessHere := false, retailPriceCents := 3200, forResaleAsTangibleInOrdinaryBusiness := false, contractorOrSubcontractorToUSForRealImprovementInCA := false, claims := { onGoodsOrConnected := TaxLaw.GoodsLaw.Label.other, sellerConvictedOfQualifyingOffense := none, purchaserConvictedOfQualifyingOffense := none }, activity := { purpose := TaxLaw.GoodsLaw.Purpose.elseWhere, purchasedFromRetailer := true, retainedHere := true, ownerActsOnRightHere := true, lesseeHasPossessionOrExercisesRightHere := false, forSaleRegularCourse := false, actualSaleInRegularCourse := false } }, otherRetailSalesOfTangibleProperty := 0, businessOfRetailAuctionsForSelfOrOthers := false, businessOfSalesOrAuctionsForStorageUseOrConsumption := false, raceOrganizerUnderBusinessProfessionsCode := false, horseClaimedAtMeeting := false, newspaperDeliveryForPublisherOrDistributor := false, agentOrder := { intermediary := TaxLaw.CheckCorporate.SalesAgent.other, source := TaxLaw.CheckCorporate.Principal.other, operatingUnderOrObtainingGoodsFromSource := false, boardFindsNecessaryForEfficientAdministration := false, boardTreatsIntermediaryAsAgent := false, boardTreatsSourceAsRetailer := false } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { authorityToTreatAsAgentAndDesignateSource := false, regardedAsAgent := false, namedRetailer := TaxLaw.GoodsLaw.Account.sellerAuctioneerOrRaceOrganizer }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6015@RTC6015.1991851»
theorem «CA:6015@RTC6015.1991851» : Checked TaxLaw.StatutoryCases.«CA:6015@RTC6015.1991851» Registered.positions5675 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6015@RTC6015.1991851».rule.agrees⟩

namespace «CA:6016.1@RTC6016.1.20262310»
def site := TaxLaw.StatutoryCases.«CA:6016.1@RTC6016.1.20262310»
theorem version : site.anchor = { key := "CA:6016.1@RTC6016.1.20262310", digest := "6805203ab17ffa11045f10d9a008259dd8e4eff8ca8aec3a311c142d1a89e3ea" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6016.1@RTC6016.1.20262310»
theorem «CA:6016.1@RTC6016.1.20262310» : Checked TaxLaw.StatutoryCases.«CA:6016.1@RTC6016.1.20262310» Registered.positions5676 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6016.1@RTC6016.1.20262310».rule.agrees⟩

namespace «CA:6016.2@RTC6016.2.20262311»
def site := TaxLaw.StatutoryCases.«CA:6016.2@RTC6016.2.20262311»
theorem version : site.anchor = { key := "CA:6016.2@RTC6016.2.20262311", digest := "824e1438bc63d63cfa152c677a81f43e5d4008ac485e849d2bef219929866654" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6016.2@RTC6016.2.20262311»
theorem «CA:6016.2@RTC6016.2.20262311» : Checked TaxLaw.StatutoryCases.«CA:6016.2@RTC6016.2.20262311» Registered.positions5677 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6016.2@RTC6016.2.20262311».rule.agrees⟩

namespace «CA:6016.3@RTC6016.3.19711777»
def site := TaxLaw.StatutoryCases.«CA:6016.3@RTC6016.3.19711777»
theorem version : site.anchor = { key := "CA:6016.3@RTC6016.3.19711777", digest := "61bb6e1402b08519a8bb6160767369027557ad9678ae6ff2d7577b00862ab952" } := rfl
def input : site.rule.Facts := { nature := { personalProperty := false, perceptible := [TaxLaw.GoodsLaw.Sense.touched] }, leasedFixture := true, breachOrTerminationRemovalRight := true, sameLessorOfRealty := false, infrastructure := TaxLaw.CheckCorporate.Infrastructure.other }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary true
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6016.3@RTC6016.3.19711777»
theorem «CA:6016.3@RTC6016.3.19711777» : Checked TaxLaw.StatutoryCases.«CA:6016.3@RTC6016.3.19711777» Registered.positions5678 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6016.3@RTC6016.3.19711777».rule.agrees⟩

namespace «CA:6016.5@RTC6016.5.19651960»
def site := TaxLaw.StatutoryCases.«CA:6016.5@RTC6016.5.19651960»
theorem version : site.anchor = { key := "CA:6016.5@RTC6016.5.19651960", digest := "140268378b7a749c04dd4d63d0eac0fb2119643658f1adf2c5a561ac766d96d1" } := rfl
def input : site.rule.Facts := { nature := { personalProperty := false, perceptible := [TaxLaw.GoodsLaw.Sense.touched] }, leasedFixture := true, breachOrTerminationRemovalRight := true, sameLessorOfRealty := false, infrastructure := TaxLaw.CheckCorporate.Infrastructure.electricTransmissionOrDistribution }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary false
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6016.5@RTC6016.5.19651960»
theorem «CA:6016.5@RTC6016.5.19651960» : Checked TaxLaw.StatutoryCases.«CA:6016.5@RTC6016.5.19651960» Registered.positions5679 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6016.5@RTC6016.5.19651960».rule.agrees⟩

namespace «CA:6016@RTC6016.194136»
def site := TaxLaw.StatutoryCases.«CA:6016@RTC6016.194136»
theorem version : site.anchor = { key := "CA:6016@RTC6016.194136", digest := "6b425f75b287272fc08bea08b81e6d105169707e9af687c4c3f0cd8201d6accb" } := rfl
def input : site.rule.Facts := { personalProperty := true, perceptible := [TaxLaw.GoodsLaw.Sense.seen, TaxLaw.GoodsLaw.Sense.felt] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary true
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6016@RTC6016.194136»
theorem «CA:6016@RTC6016.194136» : Checked TaxLaw.StatutoryCases.«CA:6016@RTC6016.194136» Registered.positions5683 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6016@RTC6016.194136».rule.agrees⟩

namespace «CA:6016@RTC6016.2026239»
def site := TaxLaw.StatutoryCases.«CA:6016@RTC6016.2026239»
theorem version : site.anchor = { key := "CA:6016@RTC6016.2026239", digest := "fe2f984386c0a866b6a015e994452de45a6f5df303cfb3449eea61e239abaa87" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6016@RTC6016.2026239»
theorem «CA:6016@RTC6016.2026239» : Checked TaxLaw.StatutoryCases.«CA:6016@RTC6016.2026239» Registered.positions5684 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6016@RTC6016.2026239».rule.agrees⟩

namespace «CA:60173@RTC60173.199491217»
def site := TaxLaw.StatutoryCases.«CA:60173@RTC60173.199491217»
theorem version : site.anchor = { key := "CA:60173@RTC60173.199491217", digest := "24777b2503c0ba6eed0b6ef9bc7906c8baa9bc1f2c93a9b7eb99d2be3d9b1f59" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.licenseRefusalHearing, recipient := TaxLaw.CheckCalifornia.NoticeParty.applicant, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60173@RTC60173.199491217»
theorem «CA:60173@RTC60173.199491217» : Checked TaxLaw.StatutoryCases.«CA:60173@RTC60173.199491217» Registered.positions5687 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60173@RTC60173.199491217».rule.agrees⟩

namespace «CA:6017@RTC6017.194136»
def site := TaxLaw.StatutoryCases.«CA:6017@RTC6017.194136»
theorem version : site.anchor = { key := "CA:6017@RTC6017.194136", digest := "6acc50172060da75e148db8ec76060c7614bbdb8c146c767fd345c09db7a367c" } := rfl
def input : site.rule.Facts := { insideExteriorLimits := true, federalOwnershipOrCession := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary true
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6017@RTC6017.194136»
theorem «CA:6017@RTC6017.194136» : Checked TaxLaw.StatutoryCases.«CA:6017@RTC6017.194136» Registered.positions5688 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6017@RTC6017.194136».rule.agrees⟩

namespace «CA:6019@RTC6019.1951870»
def site := TaxLaw.StatutoryCases.«CA:6019@RTC6019.1951870»
theorem version : site.anchor = { key := "CA:6019@RTC6019.1951870", digest := "f89edb1730dc54764b27eee0a540c2fb2f05cf29938e903b68ac723cef80d3f8" } := rfl
def input : site.rule.Facts := { actorInIndividualOrEntityCapacity := TaxLaw.GoodsLaw.Person.individual, ownRetailDays := [{ year := 2024, month := 11, day := 1 }, { year := 2025, month := 4, day := 3 }], retailAsFiduciary := [{ year := 2025, month := 4, day := 4 }], allDistinctRetailTransactionsInPeriodReviewed := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary true
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6019@RTC6019.1951870»
theorem «CA:6019@RTC6019.1951870» : Checked TaxLaw.StatutoryCases.«CA:6019@RTC6019.1951870» Registered.positions5706 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6019@RTC6019.1951870».rule.agrees⟩

namespace «CA:6023@RTC6023.19711777»
def site := TaxLaw.StatutoryCases.«CA:6023@RTC6023.19711777»
theorem version : site.anchor = { key := "CA:6023@RTC6023.19711777", digest := "62baa710cc69415eb4d22d43d9aa4b5c3f824d016ae94721a1e49d847f7b9ce8" } := rfl
def input : site.rule.Facts := TaxLaw.Leases.TransportEquipment.truck { registrableMotorTruck := true, manufacturerWeightPounds := 24000, principallyRentalBusinessOneWayOrLocalIndividualPersonalProperty := true, days := 31, identifiedAsRequiredByBoard := true, leasedToCustomer := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary false
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6023@RTC6023.19711777»
theorem «CA:6023@RTC6023.19711777» : Checked TaxLaw.StatutoryCases.«CA:6023@RTC6023.19711777» Registered.positions5732 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6023@RTC6023.19711777».rule.agrees⟩

namespace «CA:6024@RTC6024.19711777»
def site := TaxLaw.StatutoryCases.«CA:6024@RTC6024.19711777»
theorem version : site.anchor = { key := "CA:6024@RTC6024.19711777", digest := "1675c901b9af26abe0d1f22e3c6c1ee170faf8327ae152e513aa8b6229be47fc" } := rfl
def input : site.rule.Facts := { registrableMotorTruck := true, manufacturerWeightPounds := 24000, principallyRentalBusinessOneWayOrLocalIndividualPersonalProperty := true, days := 31, identifiedAsRequiredByBoard := true, leasedToCustomer := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (true, true)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6024@RTC6024.19711777»
theorem «CA:6024@RTC6024.19711777» : Checked TaxLaw.StatutoryCases.«CA:6024@RTC6024.19711777» Registered.positions5733 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6024@RTC6024.19711777».rule.agrees⟩

namespace «CA:60251@RTC60251.200092376»
def site := TaxLaw.StatutoryCases.«CA:60251@RTC60251.200092376»
theorem version : site.anchor = { key := "CA:60251@RTC60251.200092376", digest := "c22ba0f372ec09733646342f79e3c36cf94183cbbc82858dbc13c1f6f9938b44" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, penaltySection := "60250", penaltySubdivision := "e", reliefSought := true, filedFactualStatementUnderPenaltyOfPerjury := true, agencyFoundReasonableCause := true, agencyFoundCircumstancesBeyondControl := true, agencyFoundOrdinaryCare := true, agencyFoundAbsenceOfWillfulNeglect := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustRelieveOnAgencyFindings := true, swornFactualStatementStillDueUnderThisSection := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60251@RTC60251.200092376»
theorem «CA:60251@RTC60251.200092376» : Checked TaxLaw.StatutoryCases.«CA:60251@RTC60251.200092376» Registered.positions5735 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60251@RTC60251.200092376».rule.agrees⟩

namespace «CA:6025@RTC6025.20037021»
def site := TaxLaw.StatutoryCases.«CA:6025@RTC6025.20037021»
theorem version : site.anchor = { key := "CA:6025@RTC6025.20037021", digest := "dbef96b74fe7ddca835d75ee7cd0b096ed044f52c6703341242443dffa095d46" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 1, Chapter 1.5", designation := "Streamlined Sales Tax Project" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6025@RTC6025.20037021»
theorem «CA:6025@RTC6025.20037021» : Checked TaxLaw.StatutoryCases.«CA:6025@RTC6025.20037021» Registered.positions5738 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6025@RTC6025.20037021».rule.agrees⟩

namespace «CA:60303@RTC60303.199491217»
def site := TaxLaw.StatutoryCases.«CA:60303@RTC60303.199491217»
theorem version : site.anchor = { key := "CA:60303@RTC60303.199491217", digest := "bc4928f296276dd1c127fd698d42caa50489268c52520e7e4004474a311a3f19" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, party := TaxLaw.CheckCalifornia.OmissionParty.other, requiredReturnOrReport := TaxLaw.CheckCalifornia.FilingStatus.neglectedOrRefused, cause := { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := true, intentToDefraud := true, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }, assessedTaxOrFeeCents := 10001, otherNonPenaltyAmountRequiredCents := 0 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { additionalHundredthsOfCent := 250025, cumulativeWithBasePenaltyUnderRTC := 60301 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60303@RTC60303.199491217»
theorem «CA:60303@RTC60303.199491217» : Checked TaxLaw.StatutoryCases.«CA:60303@RTC60303.199491217» Registered.positions5746 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60303@RTC60303.199491217».rule.agrees⟩

namespace «CA:60304@RTC60304.199491217»
def site := TaxLaw.StatutoryCases.«CA:60304@RTC60304.199491217»
theorem version : site.anchor = { key := "CA:60304@RTC60304.199491217", digest := "866b2ded89616b038fea0cf0ca5ce16d7c7cfdd7e784c1bf39752e00fbd441b1" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.nonfilingEstimate, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [TaxLaw.CheckCalifornia.ServiceComponent.estimate, TaxLaw.CheckCalifornia.ServiceComponent.tax, TaxLaw.CheckCalifornia.ServiceComponent.interest, TaxLaw.CheckCalifornia.ServiceComponent.penalty], servePromptlyAfterDetermination := true, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60304@RTC60304.199491217»
theorem «CA:60304@RTC60304.199491217» : Checked TaxLaw.StatutoryCases.«CA:60304@RTC60304.199491217» Registered.positions5747 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60304@RTC60304.199491217».rule.agrees⟩

namespace «CA:60311@RTC60311.2024499119»
def site := TaxLaw.StatutoryCases.«CA:60311@RTC60311.2024499119»
theorem version : site.anchor = { key := "CA:60311@RTC60311.2024499119", digest := "ed459efdb0c5cad81e4a54b51832f94c47a111769f18ef8e573425ea81ac63a2" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.deficiency, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [TaxLaw.CheckCalifornia.ServiceComponent.determination], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60311@RTC60311.2024499119»
theorem «CA:60311@RTC60311.2024499119» : Checked TaxLaw.StatutoryCases.«CA:60311@RTC60311.2024499119» Registered.positions5750 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60311@RTC60311.2024499119».rule.agrees⟩

namespace «CA:60312@RTC60312.199491217»
def site := TaxLaw.StatutoryCases.«CA:60312@RTC60312.199491217»
theorem version : site.anchor = { key := "CA:60312@RTC60312.199491217", digest := "c5ca53f503b6698b9c98b8539ddc65e77b80a40f1a8878a197107bfe50bdba9e" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, determinationOrAssessmentMade := true, commissionerProposalSection := none, deficiencyComponentsCents := [(1, { negligentOrNeglectful := true, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }), (9999, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false })], firstSalesAudit := false, evidenceExcludesGoodFaithReasonableReportingBelief := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { hundredthsOfCent := 100000, expresslyCumulative := false, regulation1703GenerallyOmitOnFirstAudit := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60312@RTC60312.199491217»
theorem «CA:60312@RTC60312.199491217» : Checked TaxLaw.StatutoryCases.«CA:60312@RTC60312.199491217» Registered.positions5751 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60312@RTC60312.199491217».rule.agrees⟩

namespace «CA:60313@RTC60313.199491217»
def site := TaxLaw.StatutoryCases.«CA:60313@RTC60313.199491217»
theorem version : site.anchor = { key := "CA:60313@RTC60313.199491217", digest := "76424c45f3eb3cda5f3e3ab74cfc02af53802a8ce9ec90b8b99491721825e413" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, determinationOrAssessmentMade := true, commissionerProposalSection := none, deficiencyComponentsCents := [(1, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := true, intentToDefraud := true, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }), (9999, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false })], firstSalesAudit := false, evidenceExcludesGoodFaithReasonableReportingBelief := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { hundredthsOfCent := 250000, expresslyCumulative := false, regulation1703GenerallyOmitOnFirstAudit := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60313@RTC60313.199491217»
theorem «CA:60313@RTC60313.199491217» : Checked TaxLaw.StatutoryCases.«CA:60313@RTC60313.199491217» Registered.positions5752 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60313@RTC60313.199491217».rule.agrees⟩

namespace «CA:60340@RTC60340.2024499123»
def site := TaxLaw.StatutoryCases.«CA:60340@RTC60340.2024499123»
theorem version : site.anchor = { key := "CA:60340@RTC60340.2024499123", digest := "856116ad99a9c655db98e591ac1522d756ea0c1a883c769f6ce1e795cca89e30" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.jeopardyArticle, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := false, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60340@RTC60340.2024499123»
theorem «CA:60340@RTC60340.2024499123» : Checked TaxLaw.StatutoryCases.«CA:60340@RTC60340.2024499123» Registered.positions5768 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60340@RTC60340.2024499123».rule.agrees⟩

namespace «CA:60350@RTC60350.199491217»
def site := TaxLaw.StatutoryCases.«CA:60350@RTC60350.199491217»
theorem version : site.anchor = { key := "CA:60350@RTC60350.199491217", digest := "5e8772c9b32c492ffc031c7822b20ba8ded7d59b6b80e376e9274404890aa69a" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.other, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.PetitionDisposition.rightToPetition 132 false false)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60350@RTC60350.199491217»
theorem «CA:60350@RTC60350.199491217» : Checked TaxLaw.StatutoryCases.«CA:60350@RTC60350.199491217» Registered.positions5769 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60350@RTC60350.199491217».rule.agrees⟩

namespace «CA:60351@RTC60351.199491217»
def site := TaxLaw.StatutoryCases.«CA:60351@RTC60351.199491217»
theorem version : site.anchor = { key := "CA:60351@RTC60351.199491217", digest := "26b5feb6f2f3ca86d45053f27e66a80bb54b4dd7713b4882cf27cd726bb98b3c" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, kind := TaxLaw.CheckCalifornia.RequestKind.redetermination, written := true, specificGrounds := true, daysUntilOrderOrDecision := some 1 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { writingAndSpecificGroundsPresent := true, mayAmendToAddGrounds := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60351@RTC60351.199491217»
theorem «CA:60351@RTC60351.199491217» : Checked TaxLaw.StatutoryCases.«CA:60351@RTC60351.199491217» Registered.positions5770 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60351@RTC60351.199491217».rule.agrees⟩

namespace «CA:60352@RTC60352.199491217»
def site := TaxLaw.StatutoryCases.«CA:60352@RTC60352.199491217»
theorem version : site.anchor = { key := "CA:60352@RTC60352.199491217", digest := "3bb9ffc2a6af02ddf6a6823f6fbe71cb3b5909894f157fe067af2e71316e8d99" } := rfl
def input : site.rule.Facts := { request := { account := TaxLaw.CheckCalifornia.Account.diesel, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.other, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }, noticeIssuedDay := 100, filedDay := 132, oralHearingRequestedInPetition := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustReconsider := true, grantOralHearingWithTimeAndPlaceNoticeDays := some 10, evidenceAndArgumentBeforeBoardOrRepresentative := false, notifyCommissionerToo := false, expresslyWritten := false, noticeMethodUnderRTC := some 60173, mayContinueIfNecessary := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60352@RTC60352.199491217»
theorem «CA:60352@RTC60352.199491217» : Checked TaxLaw.StatutoryCases.«CA:60352@RTC60352.199491217» Registered.positions5771 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60352@RTC60352.199491217».rule.agrees⟩

namespace «CA:60354@RTC60354.199491217»
def site := TaxLaw.StatutoryCases.«CA:60354@RTC60354.199491217»
theorem version : site.anchor = { key := "CA:60354@RTC60354.199491217", digest := "a0c689c895341244c15eade8573949ab804220a004bf1ea96c0f47d0566e74e6" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, orderOrDecisionOnRedetermination := true, insuranceDeficiencyAssessment := false, addressedToPetitioner := true, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, notice := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 100 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { statutoryFinalityDay := 130, thisSectionMakesResultingAssessmentPayableThen := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60354@RTC60354.199491217»
theorem «CA:60354@RTC60354.199491217» : Checked TaxLaw.StatutoryCases.«CA:60354@RTC60354.199491217» Registered.positions5773 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60354@RTC60354.199491217».rule.agrees⟩

namespace «CA:60355@RTC60355.199491217»
def site := TaxLaw.StatutoryCases.«CA:60355@RTC60355.199491217»
theorem version : site.anchor = { key := "CA:60355@RTC60355.199491217", digest := "951d4607f0dc064f8c4b795613e6beb8239a7b448169f06def6f33c4e31361e4" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, finalDay := 130, consecutiveHolidaysStartingOnFinalDay := 2, principalCents := 50000, paidOrCreditedToPrincipal := [(132, 20000), (133, 30000)], asOfEndOfDay := 140 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { determinationDueInFullOnFinalityDay := 130, lastTimelyPaymentDay := 132, addedPenaltyTenthsOfCent := 30000, remittanceAndCopy := TaxLaw.CheckCalifornia.NoticeRemittance.agencyFurnishesCopyFileWithAgencyPayAgency }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60355@RTC60355.199491217»
theorem «CA:60355@RTC60355.199491217» : Checked TaxLaw.StatutoryCases.«CA:60355@RTC60355.199491217» Registered.positions5774 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60355@RTC60355.199491217».rule.agrees⟩

namespace «CA:6040@RTC6040.201952»
def site := TaxLaw.StatutoryCases.«CA:6040@RTC6040.201952»
theorem version : site.anchor = { key := "CA:6040@RTC6040.201952", digest := "577e91826d5eccf0868cbd18e1283c6e0b0ac4fed7e88b53ddf282304384118a" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 1, Chapter 1.7", designation := "Marketplace Facilitator Act" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6040@RTC6040.201952»
theorem «CA:6040@RTC6040.201952» : Checked TaxLaw.StatutoryCases.«CA:6040@RTC6040.201952» Registered.positions5792 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6040@RTC6040.201952».rule.agrees⟩

namespace «CA:60422@RTC60422.199491217»
def site := TaxLaw.StatutoryCases.«CA:60422@RTC60422.199491217»
theorem version : site.anchor = { key := "CA:60422@RTC60422.199491217", digest := "55e61f20fa7736abfcacda3881e74275c7391c7f316d67de7c1a147640e50975" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.collectDelinquency, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.mayAttachUnderCCPTitle6point5Chapter5Without485010Showing)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60422@RTC60422.199491217»
theorem «CA:60422@RTC60422.199491217» : Checked TaxLaw.StatutoryCases.«CA:60422@RTC60422.199491217» Registered.positions5799 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60422@RTC60422.199491217».rule.agrees⟩

namespace «CA:60492@RTC60492.1996100317»
def site := TaxLaw.StatutoryCases.«CA:60492@RTC60492.1996100317»
theorem version : site.anchor = { key := "CA:60492@RTC60492.1996100317", digest := "4b0b543b2e1e973674829f1b5dd32cb47ea9b1efa687d388bdc89a6a41a3efe9" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, debtorIsPartnership := true, writtenAgreement := true, titleToAllBusinessAssetsInPartnershipNameRequired := true, applicantFurnishedToAgencyAt := TaxLaw.CheckCalifornia.FurnishedAt.sellerPermitApplication }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.FirmProtection.preserveCorporations16307cAndD)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60492@RTC60492.1996100317»
theorem «CA:60492@RTC60492.1996100317» : Checked TaxLaw.StatutoryCases.«CA:60492@RTC60492.1996100317» Registered.positions5828 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60492@RTC60492.1996100317».rule.agrees⟩

namespace «CA:6051.5@RTC6051.5.200324.12»
def site := TaxLaw.StatutoryCases.«CA:6051.5@RTC6051.5.200324.12»
theorem version : site.anchor = { key := "CA:6051.5@RTC6051.5.200324.12", digest := "ff1ebdfab2d5a341cd65f9ad6211051e572d49cc9487fbb1111507837d9c9842" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6051.5@RTC6051.5.200324.12»
theorem «CA:6051.5@RTC6051.5.200324.12» : Checked TaxLaw.StatutoryCases.«CA:6051.5@RTC6051.5.200324.12» Registered.positions5853 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6051.5@RTC6051.5.200324.12».rule.agrees⟩

namespace «CA:6051.6@RTC6051.6.2003134»
def site := TaxLaw.StatutoryCases.«CA:6051.6@RTC6051.6.2003134»
theorem version : site.anchor = { key := "CA:6051.6@RTC6051.6.2003134", digest := "faf302fc8554ed4c6ddd384c45117c48164020a46f3d19bcc5b22027397c3292" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6051.6@RTC6051.6.2003134»
theorem «CA:6051.6@RTC6051.6.2003134» : Checked TaxLaw.StatutoryCases.«CA:6051.6@RTC6051.6.2003134» Registered.positions5854 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6051.6@RTC6051.6.2003134».rule.agrees⟩

namespace «CA:60523@RTC60523.199491217»
def site := TaxLaw.StatutoryCases.«CA:60523@RTC60523.199491217»
theorem version : site.anchor = { key := "CA:60523@RTC60523.199491217", digest := "3d0ab09ee09e683b86fdcdb40ccabfa1d2f80feb2f6f85fd7a6ab69696e3d0ac" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, kind := TaxLaw.CheckCalifornia.RequestKind.taxRefund, inWriting := true, identifiesSpecificGrounds := true, signature := TaxLaw.CheckCalifornia.Signature.claimant, classMembers := [] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ClaimForm.meetsThisSectionsForm)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60523@RTC60523.199491217»
theorem «CA:60523@RTC60523.199491217» : Checked TaxLaw.StatutoryCases.«CA:60523@RTC60523.199491217» Registered.positions5865 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60523@RTC60523.199491217».rule.agrees⟩

namespace «CA:60525@RTC60525.199842015»
def site := TaxLaw.StatutoryCases.«CA:60525@RTC60525.199842015»
theorem version : site.anchor = { key := "CA:60525@RTC60525.199842015", digest := "06059b63931f6947ed759c5938e0f64d08d999f9f8bd235f14cadab654596202" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, overpaidCents := 2100, insurerOrSurplusLineBroker := true, agencyFoundIntentional := false, agencyFoundCareless := false, agencyFoundOutsideBonaFideOrderlyDischargeOfReasonablySupposedLiability := false, filedRefundClaim := true, claimantRequestedDeferral := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { allInterestOnOverpaymentForbidden := false, mayConditionDeferralOnWaiverLimitedToRequestedPeriod := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60525@RTC60525.199842015»
theorem «CA:60525@RTC60525.199842015» : Checked TaxLaw.StatutoryCases.«CA:60525@RTC60525.199842015» Registered.positions5867 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60525@RTC60525.199842015».rule.agrees⟩

namespace «CA:6052@RTC6052.20262312»
def site := TaxLaw.StatutoryCases.«CA:6052@RTC6052.20262312»
theorem version : site.anchor = { key := "CA:6052@RTC6052.20262312", digest := "d9217ee85f4dfd27e3d53c1eda99674f0edd520caead469f094879a20b84cbc5" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6052@RTC6052.20262312»
theorem «CA:6052@RTC6052.20262312» : Checked TaxLaw.StatutoryCases.«CA:6052@RTC6052.20262312» Registered.positions5868 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6052@RTC6052.20262312».rule.agrees⟩

namespace «CA:60541@RTC60541.199491217»
def site := TaxLaw.StatutoryCases.«CA:60541@RTC60541.199491217»
theorem version : site.anchor = { key := "CA:60541@RTC60541.199491217", digest := "9d9ee1c8a9871a358759cb22d4bc28327997104a11896a31eb6f8d072f4bf2b2" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, defendant := TaxLaw.CheckCalifornia.ProcessDefendant.state, conduct := TaxLaw.CheckCalifornia.Restraint.collectTax, agencyDeterminedTax := true, collectingPropertyTaxInBankruptcy := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { thisSectionForbidsIssuingRestraint := true, countyMayRequestReasonableAttorneyFees := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60541@RTC60541.199491217»
theorem «CA:60541@RTC60541.199491217» : Checked TaxLaw.StatutoryCases.«CA:60541@RTC60541.199491217» Registered.positions5869 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60541@RTC60541.199491217».rule.agrees⟩

namespace «CA:60546@RTC60546.199491217»
def site := TaxLaw.StatutoryCases.«CA:60546@RTC60546.199491217»
theorem version : site.anchor = { key := "CA:60546@RTC60546.199491217", digest := "e02906a328c34a18060c188c67f431c4e82c0d3f6fae7f48c71321de83515eb7" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, judgmentForPlaintiff := true, judgmentAgainstFTB := false, rtcCauseOfAction := 0, awardedCents := 10000, status := TaxLaw.CheckCalifornia.TaxpayerStatus.normal, balances := [{ account := TaxLaw.CheckCalifornia.Account.diesel, category := TaxLaw.CheckCalifornia.DebtKind.otherTax, dueCents := 2000, payable := true }, { account := TaxLaw.CheckCalifornia.Account.diesel, category := TaxLaw.CheckCalifornia.DebtKind.interest, dueCents := 200, payable := true }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { creditFirstCents := 2200, refundBalanceCents := 7800, refundTo := TaxLaw.CheckCalifornia.TaxRecipient.plaintiff, thisSectionRequiresTreasurerOnControllerWarrant := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60546@RTC60546.199491217»
theorem «CA:60546@RTC60546.199491217» : Checked TaxLaw.StatutoryCases.«CA:60546@RTC60546.199491217» Registered.positions5874 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60546@RTC60546.199491217».rule.agrees⟩

namespace «CA:60548@RTC60548.199491217»
def site := TaxLaw.StatutoryCases.«CA:60548@RTC60548.199491217»
theorem version : site.anchor = { key := "CA:60548@RTC60548.199491217", digest := "31f4f03584e86af729a40da46083b5b4aacbbc16ac20cdf337e7cbdca9cd075a" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, defendant := TaxLaw.CheckCalifornia.DefendantAuthority.taxAgency, recoveryOfPaidItem := some (TaxLaw.CheckCalifornia.PaidItem.tax), rtcCauseOfAction := 0, payerId := 1, broughtById := 2, inNameOfId := 2, assignments := [{ assigneeId := 2, acquiredUnderlyingBusiness := false, succeededToInterestByAcquisition := false }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { assigneeBar := true, separateOtherPayerBar := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60548@RTC60548.199491217»
theorem «CA:60548@RTC60548.199491217» : Checked TaxLaw.StatutoryCases.«CA:60548@RTC60548.199491217» Registered.positions5876 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60548@RTC60548.199491217».rule.agrees⟩

namespace «CA:6054@RTC6054.20262313»
def site := TaxLaw.StatutoryCases.«CA:6054@RTC6054.20262313»
theorem version : site.anchor = { key := "CA:6054@RTC6054.20262313", digest := "ca50b1094defc2162dd36cf18cc1d7b56caf7930fa7557d7b0fd610116ce378b" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6054@RTC6054.20262313»
theorem «CA:6054@RTC6054.20262313» : Checked TaxLaw.StatutoryCases.«CA:6054@RTC6054.20262313» Registered.positions5877 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6054@RTC6054.20262313».rule.agrees⟩

namespace «CA:6055@RTC6055.20243410»
def site := TaxLaw.StatutoryCases.«CA:6055@RTC6055.20243410»
theorem version : site.anchor = { key := "CA:6055@RTC6055.20243410", digest := "8f3d3423b59431baef75a93cd703121c6ffcd94c22bbc9eb457621deab0dfb0a" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6055@RTC6055.20243410»
theorem «CA:6055@RTC6055.20243410» : Checked TaxLaw.StatutoryCases.«CA:6055@RTC6055.20243410» Registered.positions5878 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6055@RTC6055.20243410».rule.agrees⟩

namespace «CA:60562@RTC60562.199860958»
def site := TaxLaw.StatutoryCases.«CA:60562@RTC60562.199860958»
theorem version : site.anchor = { key := "CA:60562@RTC60562.199860958", digest := "4e2bad34a4d17bd217bd3babcc4f2aae2a1a87c9c9a1bf3ccb95422da396b3a6" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.CourtEffect.courtMayOrderVenueChange)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60562@RTC60562.199860958»
theorem «CA:60562@RTC60562.199860958» : Checked TaxLaw.StatutoryCases.«CA:60562@RTC60562.199860958» Registered.positions5881 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60562@RTC60562.199860958».rule.agrees⟩

namespace «CA:60563@RTC60563.199860959»
def site := TaxLaw.StatutoryCases.«CA:60563@RTC60563.199860959»
theorem version : site.anchor = { key := "CA:60563@RTC60563.199860959", digest := "e9047fd135720b777a1dca39afe85bc9a90a66ccdb9cafa69dd83971984b6ea0" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralMustProsecuteCivilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60563@RTC60563.199860959»
theorem «CA:60563@RTC60563.199860959» : Checked TaxLaw.StatutoryCases.«CA:60563@RTC60563.199860959» Registered.positions5882 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60563@RTC60563.199860959».rule.agrees⟩

namespace «CA:60610@RTC60610.199491217»
def site := TaxLaw.StatutoryCases.«CA:60610@RTC60610.199491217»
theorem version : site.anchor = { key := "CA:60610@RTC60610.199491217", digest := "a8f6ec95f6b2477e606555fc7a28a8751a7c8d5c29bdc21e6a98a0b25d7044cb" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, noticeRequiredInPart := true, partProvidesForMailOrService := true, specificMethodOtherwiseRequired := false, administrativeOrCourtProceeding := true, certifyingParty := TaxLaw.CheckCalifornia.Officer.agencyEmployee, methodStatedOnCertificate := TaxLaw.CheckCalifornia.Delivery.mail }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { primaFacieProofOfFactAndRegularity := true, mayMailOrServePersonallyLikeDeficiencyNotice := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60610@RTC60610.199491217»
theorem «CA:60610@RTC60610.199491217» : Checked TaxLaw.StatutoryCases.«CA:60610@RTC60610.199491217» Registered.positions5895 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60610@RTC60610.199491217».rule.agrees⟩

namespace «CA:60611.1@RTC60611.1.201410557»
def site := TaxLaw.StatutoryCases.«CA:60611.1@RTC60611.1.201410557»
theorem version : site.anchor = { key := "CA:60611.1@RTC60611.1.201410557", digest := "7b91707c73ed72748c8f8e7c79cffbd2ba32454caa1dd6bba096bfafaf5e4862" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, charge := TaxLaw.CheckCalifornia.AuditCharge.taxedUnderPart, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60611.1@RTC60611.1.201410557»
theorem «CA:60611.1@RTC60611.1.201410557» : Checked TaxLaw.StatutoryCases.«CA:60611.1@RTC60611.1.201410557» Registered.positions5896 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60611.1@RTC60611.1.201410557».rule.agrees⟩

namespace «CA:60611.2@RTC60611.2.201410558»
def site := TaxLaw.StatutoryCases.«CA:60611.2@RTC60611.2.201410558»
theorem version : site.anchor = { key := "CA:60611.2@RTC60611.2.201410558", digest := "ab2d14633664aa7946801a42778ce632a06779618486e4e612ed8ca0aec9a109" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, selectedByAgency := true, additionalCriteriaImposed := false, agencyIdentified := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactions, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionSchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], examinedForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records, TaxLaw.CheckCalifornia.AuditMaterial.equipment], madeAvailableForVerification := [TaxLaw.CheckCalifornia.AuditMaterial.computations] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { agencyMustIdentify := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactions, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionSchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], participantMustReviewForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records, TaxLaw.CheckCalifornia.AuditMaterial.equipment], participantMustMakeAvailable := [TaxLaw.CheckCalifornia.AuditMaterial.computations, TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records, TaxLaw.CheckCalifornia.AuditMaterial.equipment], agencyRequirementsIdentified := true, examinationComplete := true, disclosureComplete := false, sameInformationRequiredInOtherAudits := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60611.2@RTC60611.2.201410558»
theorem «CA:60611.2@RTC60611.2.201410558» : Checked TaxLaw.StatutoryCases.«CA:60611.2@RTC60611.2.201410558» Registered.positions5897 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60611.2@RTC60611.2.201410558».rule.agrees⟩

namespace «CA:60611.3@RTC60611.3.201410559»
def site := TaxLaw.StatutoryCases.«CA:60611.3@RTC60611.3.201410559»
theorem version : site.anchor = { key := "CA:60611.3@RTC60611.3.201410559", digest := "7d28f011bf86aad2dc00471e7ba66deb04b8f725d1f24c127ed48e919990caea" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, assertedPowerUnderRTC := 60606, requested := TaxLaw.CheckCalifornia.AuditMaterial.records }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ReservedPower.managedAuditDoesNotLimitExamination 60606)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60611.3@RTC60611.3.201410559»
theorem «CA:60611.3@RTC60611.3.201410559» : Checked TaxLaw.StatutoryCases.«CA:60611.3@RTC60611.3.201410559» Registered.positions5898 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60611.3@RTC60611.3.201410559».rule.agrees⟩

namespace «CA:60611.4@RTC60611.4.201410560»
def site := TaxLaw.StatutoryCases.«CA:60611.4@RTC60611.4.201410560»
theorem version : site.anchor = { key := "CA:60611.4@RTC60611.4.201410560", digest := "3c738b566a746d74275d2a17522da0d3ad0b673bdd384ead8677d51983b6bfea" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, beganManagedAudit := true, completed := true, verifiedByAgency := true, agreementVoidedByAgency := false, failedRequirementNumbers := [], periodStart := 1, periodEnd := 90, liabilityDay := 90, unpaidCents := 10000, ordinaryAnnualBasisPoints := 900, instructedPaymentStart := 95, instructedPaymentEnd := 105 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { reducedRateHalfBasisPoints := some 900, mustPayLiabilityAndInterestWithin := some (95, 105), agencyMayResumeExaminationUnderLaw := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60611.4@RTC60611.4.201410560»
theorem «CA:60611.4@RTC60611.4.201410560» : Checked TaxLaw.StatutoryCases.«CA:60611.4@RTC60611.4.201410560» Registered.positions5899 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60611.4@RTC60611.4.201410560».rule.agrees⟩

namespace «CA:60611@RTC60611.201410556»
def site := TaxLaw.StatutoryCases.«CA:60611@RTC60611.201410556»
theorem version : site.anchor = { key := "CA:60611@RTC60611.201410556", digest := "0cd57caaa297107b4690b8c72b5fb8d013c7b9bb2771af67789efd16d2370da3" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.diesel, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, charge := TaxLaw.CheckCalifornia.AuditCharge.taxedUnderPart, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:60611@RTC60611.201410556»
theorem «CA:60611@RTC60611.201410556» : Checked TaxLaw.StatutoryCases.«CA:60611@RTC60611.201410556» Registered.positions5900 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:60611@RTC60611.201410556».rule.agrees⟩

namespace «CA:6201.55@RTC6201.55.20262314»
def site := TaxLaw.StatutoryCases.«CA:6201.55@RTC6201.55.20262314»
theorem version : site.anchor = { key := "CA:6201.55@RTC6201.55.20262314", digest := "5fe07475d5d572d5cc05228de0bd7f3d8ec595c1a107f2697e0263256ff24f59" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6201.55@RTC6201.55.20262314»
theorem «CA:6201.55@RTC6201.55.20262314» : Checked TaxLaw.StatutoryCases.«CA:6201.55@RTC6201.55.20262314» Registered.positions6019 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6201.55@RTC6201.55.20262314».rule.agrees⟩

namespace «CA:6201.5@RTC6201.5.200324.14»
def site := TaxLaw.StatutoryCases.«CA:6201.5@RTC6201.5.200324.14»
theorem version : site.anchor = { key := "CA:6201.5@RTC6201.5.200324.14", digest := "cca134a26393f9b7d9cc630b6889ec256c466dba93b18fd61e40a98903f59002" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6201.5@RTC6201.5.200324.14»
theorem «CA:6201.5@RTC6201.5.200324.14» : Checked TaxLaw.StatutoryCases.«CA:6201.5@RTC6201.5.200324.14» Registered.positions6020 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6201.5@RTC6201.5.200324.14».rule.agrees⟩

namespace «CA:6201.6@RTC6201.6.2003136»
def site := TaxLaw.StatutoryCases.«CA:6201.6@RTC6201.6.2003136»
theorem version : site.anchor = { key := "CA:6201.6@RTC6201.6.2003136", digest := "e0082496d8154fc3896851be8a184154d0b0b22e23292001c1fb3d630c65d869" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6201.6@RTC6201.6.2003136»
theorem «CA:6201.6@RTC6201.6.2003136» : Checked TaxLaw.StatutoryCases.«CA:6201.6@RTC6201.6.2003136» Registered.positions6021 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6201.6@RTC6201.6.2003136».rule.agrees⟩

namespace «CA:6201.7@RTC6201.7.2009183»
def site := TaxLaw.StatutoryCases.«CA:6201.7@RTC6201.7.2009183»
theorem version : site.anchor = { key := "CA:6201.7@RTC6201.7.2009183", digest := "5543a6f91aa2fe5bd677d91f1ef2e11fecf91c63ed20af2557fddf6f9edf5104" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6201.7@RTC6201.7.2009183»
theorem «CA:6201.7@RTC6201.7.2009183» : Checked TaxLaw.StatutoryCases.«CA:6201.7@RTC6201.7.2009183» Registered.positions6022 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6201.7@RTC6201.7.2009183».rule.agrees⟩

namespace «CA:6203.5@RTC6203.5.20243412»
def site := TaxLaw.StatutoryCases.«CA:6203.5@RTC6203.5.20243412»
theorem version : site.anchor = { key := "CA:6203.5@RTC6203.5.20243412", digest := "cb2d937cee9e7876ac0d2ae5499d20678a4ed7148d2c9967926784531c267b96" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6203.5@RTC6203.5.20243412»
theorem «CA:6203.5@RTC6203.5.20243412» : Checked TaxLaw.StatutoryCases.«CA:6203.5@RTC6203.5.20243412» Registered.positions6030 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6203.5@RTC6203.5.20243412».rule.agrees⟩

namespace «CA:6362.4@RTC6362.4.20262315»
def site := TaxLaw.StatutoryCases.«CA:6362.4@RTC6362.4.20262315»
theorem version : site.anchor = { key := "CA:6362.4@RTC6362.4.20262315", digest := "a0d1f7d12956e5c6b5e0b90658a4ef29957bad8dae27689a00e2db068e26d2a4" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6362.4@RTC6362.4.20262315»
theorem «CA:6362.4@RTC6362.4.20262315» : Checked TaxLaw.StatutoryCases.«CA:6362.4@RTC6362.4.20262315» Registered.positions6108 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6362.4@RTC6362.4.20262315».rule.agrees⟩

namespace «CA:6372.1@RTC6372.1.20262317»
def site := TaxLaw.StatutoryCases.«CA:6372.1@RTC6372.1.20262317»
theorem version : site.anchor = { key := "CA:6372.1@RTC6372.1.20262317", digest := "4c9e147d969b9f615b800b4913819daf74576f02b03e3fbe2c14cf41050d0066" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6372.1@RTC6372.1.20262317»
theorem «CA:6372.1@RTC6372.1.20262317» : Checked TaxLaw.StatutoryCases.«CA:6372.1@RTC6372.1.20262317» Registered.positions6149 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6372.1@RTC6372.1.20262317».rule.agrees⟩

namespace «CA:6372@RTC6372.20262316»
def site := TaxLaw.StatutoryCases.«CA:6372@RTC6372.20262316»
theorem version : site.anchor = { key := "CA:6372@RTC6372.20262316", digest := "3fbc0b4e058531ac44a93e15f1deda20ec53e3dc0062dabf4bf48e02e9272508" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6372@RTC6372.20262316»
theorem «CA:6372@RTC6372.20262316» : Checked TaxLaw.StatutoryCases.«CA:6372@RTC6372.20262316» Registered.positions6150 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6372@RTC6372.20262316».rule.agrees⟩

namespace «CA:6406@RTC6406.20262318»
def site := TaxLaw.StatutoryCases.«CA:6406@RTC6406.20262318»
theorem version : site.anchor = { key := "CA:6406@RTC6406.20262318", digest := "2bf39d37f28d9e86f4562ea51e5cfdf67a702ad9feec69410678eb15f9d9cabc" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6406@RTC6406.20262318»
theorem «CA:6406@RTC6406.20262318» : Checked TaxLaw.StatutoryCases.«CA:6406@RTC6406.20262318» Registered.positions6186 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6406@RTC6406.20262318».rule.agrees⟩

namespace «CA:6479.4@RTC6479.4.19914734»
def site := TaxLaw.StatutoryCases.«CA:6479.4@RTC6479.4.19914734»
theorem version : site.anchor = { key := "CA:6479.4@RTC6479.4.19914734", digest := "8e1b720ea467330fa0ba3a4c636f554a26321a59ef7421b26a1bbf3fed50e45c" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, penaltySection := "6479.3", penaltySubdivision := "e", reliefSought := true, filedFactualStatementUnderPenaltyOfPerjury := true, agencyFoundReasonableCause := true, agencyFoundCircumstancesBeyondControl := true, agencyFoundOrdinaryCare := true, agencyFoundAbsenceOfWillfulNeglect := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustRelieveOnAgencyFindings := true, swornFactualStatementStillDueUnderThisSection := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6479.4@RTC6479.4.19914734»
theorem «CA:6479.4@RTC6479.4.19914734» : Checked TaxLaw.StatutoryCases.«CA:6479.4@RTC6479.4.19914734» Registered.positions6221 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6479.4@RTC6479.4.19914734».rule.agrees⟩

namespace «CA:6484@RTC6484.194136»
def site := TaxLaw.StatutoryCases.«CA:6484@RTC6484.194136»
theorem version : site.anchor = { key := "CA:6484@RTC6484.194136", digest := "c4fedc2b37ec2c197df95ede1bb2c438849ac0eeef9661853eb39abc881a8c76" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, determinationOrAssessmentMade := true, commissionerProposalSection := none, deficiencyComponentsCents := [(1, { negligentOrNeglectful := true, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }), (9999, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false })], firstSalesAudit := false, evidenceExcludesGoodFaithReasonableReportingBelief := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { hundredthsOfCent := 100000, expresslyCumulative := false, regulation1703GenerallyOmitOnFirstAudit := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6484@RTC6484.194136»
theorem «CA:6484@RTC6484.194136» : Checked TaxLaw.StatutoryCases.«CA:6484@RTC6484.194136» Registered.positions6236 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6484@RTC6484.194136».rule.agrees⟩

namespace «CA:6485@RTC6485.194136»
def site := TaxLaw.StatutoryCases.«CA:6485@RTC6485.194136»
theorem version : site.anchor = { key := "CA:6485@RTC6485.194136", digest := "d9d6dd928586530814bd7a009bc6263d61267f54f1dfdc02395dd20b2a1af589" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, determinationOrAssessmentMade := true, commissionerProposalSection := none, deficiencyComponentsCents := [(1, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := true, intentToDefraud := true, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }), (9999, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false })], firstSalesAudit := false, evidenceExcludesGoodFaithReasonableReportingBelief := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { hundredthsOfCent := 250000, expresslyCumulative := false, regulation1703GenerallyOmitOnFirstAudit := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6485@RTC6485.194136»
theorem «CA:6485@RTC6485.194136» : Checked TaxLaw.StatutoryCases.«CA:6485@RTC6485.194136» Registered.positions6238 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6485@RTC6485.194136».rule.agrees⟩

namespace «CA:6486@RTC6486.20244992»
def site := TaxLaw.StatutoryCases.«CA:6486@RTC6486.20244992»
theorem version : site.anchor = { key := "CA:6486@RTC6486.20244992", digest := "9a4f900681a7b9c912056172fadd5bee35c44985955eb5f3c03edd402cde4f73" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.deficiency, recipient := TaxLaw.CheckCalifornia.NoticeParty.retailer, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [TaxLaw.CheckCalifornia.ServiceComponent.determination], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6486@RTC6486.20244992»
theorem «CA:6486@RTC6486.20244992» : Checked TaxLaw.StatutoryCases.«CA:6486@RTC6486.20244992» Registered.positions6239 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6486@RTC6486.20244992».rule.agrees⟩

namespace «CA:6514@RTC6514.1941247»
def site := TaxLaw.StatutoryCases.«CA:6514@RTC6514.1941247»
theorem version : site.anchor = { key := "CA:6514@RTC6514.1941247", digest := "9e08aba5efec274d4473cf3b685b60d5f10383b9439c48161ac8b2eb31e4de47" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, party := TaxLaw.CheckCalifornia.OmissionParty.other, requiredReturnOrReport := TaxLaw.CheckCalifornia.FilingStatus.neglectedOrRefused, cause := { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := true, intentToDefraud := true, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }, assessedTaxOrFeeCents := 10001, otherNonPenaltyAmountRequiredCents := 0 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { additionalHundredthsOfCent := 250025, cumulativeWithBasePenaltyUnderRTC := 6511 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6514@RTC6514.1941247»
theorem «CA:6514@RTC6514.1941247» : Checked TaxLaw.StatutoryCases.«CA:6514@RTC6514.1941247» Registered.positions6256 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6514@RTC6514.1941247».rule.agrees⟩

namespace «CA:6515@RTC6515.202449910»
def site := TaxLaw.StatutoryCases.«CA:6515@RTC6515.202449910»
theorem version : site.anchor = { key := "CA:6515@RTC6515.202449910", digest := "8993b54c3b3bcb3fd0e6c56e7f72cf787a5965dc584cbcd99508d04bd03882a2" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.nonfilingEstimate, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [TaxLaw.CheckCalifornia.ServiceComponent.estimate, TaxLaw.CheckCalifornia.ServiceComponent.determination, TaxLaw.CheckCalifornia.ServiceComponent.penalty], servePromptlyAfterDetermination := true, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6515@RTC6515.202449910»
theorem «CA:6515@RTC6515.202449910» : Checked TaxLaw.StatutoryCases.«CA:6515@RTC6515.202449910» Registered.positions6257 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6515@RTC6515.202449910».rule.agrees⟩

namespace «CA:6539@RTC6539.202449911»
def site := TaxLaw.StatutoryCases.«CA:6539@RTC6539.202449911»
theorem version : site.anchor = { key := "CA:6539@RTC6539.202449911", digest := "1d5efa106254c502c70309b5df6e263aa6a504e884ebcf234108d5722a40e5ba" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.jeopardyArticle, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6539@RTC6539.202449911»
theorem «CA:6539@RTC6539.202449911» : Checked TaxLaw.StatutoryCases.«CA:6539@RTC6539.202449911» Registered.positions6262 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6539@RTC6539.202449911».rule.agrees⟩

namespace «CA:6561.5@RTC6561.5.1967881»
def site := TaxLaw.StatutoryCases.«CA:6561.5@RTC6561.5.1967881»
theorem version : site.anchor = { key := "CA:6561.5@RTC6561.5.1967881", digest := "775b24949299885df61dfad6fdb394ea57323283804145dba80d6a14a422ad5a" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, kind := TaxLaw.CheckCalifornia.RequestKind.redetermination, written := true, specificGrounds := true, daysUntilOrderOrDecision := some 1 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { writingAndSpecificGroundsPresent := true, mayAmendToAddGrounds := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6561.5@RTC6561.5.1967881»
theorem «CA:6561.5@RTC6561.5.1967881» : Checked TaxLaw.StatutoryCases.«CA:6561.5@RTC6561.5.1967881» Registered.positions6263 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6561.5@RTC6561.5.1967881».rule.agrees⟩

namespace «CA:6561@RTC6561.1982454149»
def site := TaxLaw.StatutoryCases.«CA:6561@RTC6561.1982454149»
theorem version : site.anchor = { key := "CA:6561@RTC6561.1982454149", digest := "e93907431ade4048172c20a3ae49f962ccfce65171b6e9c37e88b2da3bfa0607" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.retailer, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.PetitionDisposition.rightToPetition 132 false false)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6561@RTC6561.1982454149»
theorem «CA:6561@RTC6561.1982454149» : Checked TaxLaw.StatutoryCases.«CA:6561@RTC6561.1982454149» Registered.positions6264 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6561@RTC6561.1982454149».rule.agrees⟩

namespace «CA:6562@RTC6562.194136»
def site := TaxLaw.StatutoryCases.«CA:6562@RTC6562.194136»
theorem version : site.anchor = { key := "CA:6562@RTC6562.194136", digest := "b09aeab5b528079cccd594318fc9989924747e428905f17bc3084442eeecbd51" } := rfl
def input : site.rule.Facts := { request := { account := TaxLaw.CheckCalifornia.Account.sales, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.retailer, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }, noticeIssuedDay := 100, filedDay := 132, oralHearingRequestedInPetition := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustReconsider := true, grantOralHearingWithTimeAndPlaceNoticeDays := some 10, evidenceAndArgumentBeforeBoardOrRepresentative := false, notifyCommissionerToo := false, expresslyWritten := false, noticeMethodUnderRTC := none, mayContinueIfNecessary := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6562@RTC6562.194136»
theorem «CA:6562@RTC6562.194136» : Checked TaxLaw.StatutoryCases.«CA:6562@RTC6562.194136» Registered.positions6265 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6562@RTC6562.194136».rule.agrees⟩

namespace «CA:6564@RTC6564.194136»
def site := TaxLaw.StatutoryCases.«CA:6564@RTC6564.194136»
theorem version : site.anchor = { key := "CA:6564@RTC6564.194136", digest := "d6270cb43499a8207a958a6ff76daaa4181f0578c8b22049f8922177888344c9" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, orderOrDecisionOnRedetermination := true, insuranceDeficiencyAssessment := false, addressedToPetitioner := true, recipient := TaxLaw.CheckCalifornia.NoticeParty.retailer, notice := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 100 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { statutoryFinalityDay := 130, thisSectionMakesResultingAssessmentPayableThen := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6564@RTC6564.194136»
theorem «CA:6564@RTC6564.194136» : Checked TaxLaw.StatutoryCases.«CA:6564@RTC6564.194136» Registered.positions6267 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6564@RTC6564.194136».rule.agrees⟩

namespace «CA:6565@RTC6565.194136»
def site := TaxLaw.StatutoryCases.«CA:6565@RTC6565.194136»
theorem version : site.anchor = { key := "CA:6565@RTC6565.194136", digest := "a3a9eaa2f5d3108e9471a701c4c9e61878c43ce1875e626080f016b02ef74255" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, finalDay := 130, consecutiveHolidaysStartingOnFinalDay := 2, principalCents := 50000, paidOrCreditedToPrincipal := [(132, 20000), (133, 30000)], asOfEndOfDay := 140 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { determinationDueInFullOnFinalityDay := 130, lastTimelyPaymentDay := 132, addedPenaltyTenthsOfCent := 30000, remittanceAndCopy := TaxLaw.CheckCalifornia.NoticeRemittance.noAdditionalDirectionHere }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6565@RTC6565.194136»
theorem «CA:6565@RTC6565.194136» : Checked TaxLaw.StatutoryCases.«CA:6565@RTC6565.194136» Registered.positions6268 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6565@RTC6565.194136».rule.agrees⟩

namespace «CA:6566@RTC6566.202449912»
def site := TaxLaw.StatutoryCases.«CA:6566@RTC6566.202449912»
theorem version : site.anchor = { key := "CA:6566@RTC6566.202449912", digest := "994c90d54742cd33076081e46e03ae466ecf84303af545f277db6149f82adbaf" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.redeterminationArticle, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6566@RTC6566.202449912»
theorem «CA:6566@RTC6566.202449912» : Checked TaxLaw.StatutoryCases.«CA:6566@RTC6566.202449912» Registered.positions6269 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6566@RTC6566.202449912».rule.agrees⟩

namespace «CA:6712@RTC6712.194136»
def site := TaxLaw.StatutoryCases.«CA:6712@RTC6712.194136»
theorem version : site.anchor = { key := "CA:6712@RTC6712.194136", digest := "5ae18d445f6e1c7ac1064628d57707fd4e4ad647300611a37a5f0331e12e5a0c" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.collectDelinquency, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralMustProsecuteCivilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6712@RTC6712.194136»
theorem «CA:6712@RTC6712.194136» : Checked TaxLaw.StatutoryCases.«CA:6712@RTC6712.194136» Registered.positions6289 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6712@RTC6712.194136».rule.agrees⟩

namespace «CA:6713@RTC6713.19741516»
def site := TaxLaw.StatutoryCases.«CA:6713@RTC6713.19741516»
theorem version : site.anchor = { key := "CA:6713@RTC6713.19741516", digest := "38236d352b9730c726dc990271286882aeaaff9ca821e4fea07c91486185c77d" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.collectDelinquency, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.mayAttachUnderCCPTitle6point5Chapter5Without485010Showing)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6713@RTC6713.19741516»
theorem «CA:6713@RTC6713.19741516» : Checked TaxLaw.StatutoryCases.«CA:6713@RTC6713.19741516» Registered.positions6290 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6713@RTC6713.19741516».rule.agrees⟩

namespace «CA:6831@RTC6831.199610034.5»
def site := TaxLaw.StatutoryCases.«CA:6831@RTC6831.199610034.5»
theorem version : site.anchor = { key := "CA:6831@RTC6831.199610034.5", digest := "82967b4dbb0de6c72908e3f769581dba3c84aaafaeff3700fcffc7225ebf2583" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, debtorIsPartnership := true, writtenAgreement := true, titleToAllBusinessAssetsInPartnershipNameRequired := true, applicantFurnishedToAgencyAt := TaxLaw.CheckCalifornia.FurnishedAt.sellerPermitApplication }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.FirmProtection.preserveCorporations16307cAndD)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6831@RTC6831.199610034.5»
theorem «CA:6831@RTC6831.199610034.5» : Checked TaxLaw.StatutoryCases.«CA:6831@RTC6831.199610034.5» Registered.positions6330 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6831@RTC6831.199610034.5».rule.agrees⟩

namespace «CA:6904@RTC6904.1987385»
def site := TaxLaw.StatutoryCases.«CA:6904@RTC6904.1987385»
theorem version : site.anchor = { key := "CA:6904@RTC6904.1987385", digest := "bc0dcfafe8fca0e5964af3374fddb1d19fe415196961446366666e79dfa7a2b0" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, kind := TaxLaw.CheckCalifornia.RequestKind.taxRefund, inWriting := true, identifiesSpecificGrounds := true, signature := TaxLaw.CheckCalifornia.Signature.claimant, classMembers := [] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ClaimForm.meetsThisSectionsForm)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6904@RTC6904.1987385»
theorem «CA:6904@RTC6904.1987385» : Checked TaxLaw.StatutoryCases.«CA:6904@RTC6904.1987385» Registered.positions6357 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6904@RTC6904.1987385».rule.agrees⟩

namespace «CA:6908@RTC6908.1968540»
def site := TaxLaw.StatutoryCases.«CA:6908@RTC6908.1968540»
theorem version : site.anchor = { key := "CA:6908@RTC6908.1968540", digest := "5c6ac2ca05ddb3e6c69cea667a466fbd9838d84daf1710bac694db2aee79cfbb" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, overpaidCents := 2100, insurerOrSurplusLineBroker := true, agencyFoundIntentional := false, agencyFoundCareless := false, agencyFoundOutsideBonaFideOrderlyDischargeOfReasonablySupposedLiability := false, filedRefundClaim := true, claimantRequestedDeferral := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { allInterestOnOverpaymentForbidden := false, mayConditionDeferralOnWaiverLimitedToRequestedPeriod := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6908@RTC6908.1968540»
theorem «CA:6908@RTC6908.1968540» : Checked TaxLaw.StatutoryCases.«CA:6908@RTC6908.1968540» Registered.positions6361 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6908@RTC6908.1968540».rule.agrees⟩

namespace «CA:6931@RTC6931.194136»
def site := TaxLaw.StatutoryCases.«CA:6931@RTC6931.194136»
theorem version : site.anchor = { key := "CA:6931@RTC6931.194136", digest := "3188fc14ca42aa81f1ce471e8475ca2896b521958ff44cc5cb1c2775bb3fd539" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, defendant := TaxLaw.CheckCalifornia.ProcessDefendant.state, conduct := TaxLaw.CheckCalifornia.Restraint.collectTax, agencyDeterminedTax := true, collectingPropertyTaxInBankruptcy := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { thisSectionForbidsIssuingRestraint := true, countyMayRequestReasonableAttorneyFees := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6931@RTC6931.194136»
theorem «CA:6931@RTC6931.194136» : Checked TaxLaw.StatutoryCases.«CA:6931@RTC6931.194136» Registered.positions6363 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6931@RTC6931.194136».rule.agrees⟩

namespace «CA:6935@RTC6935.1945926»
def site := TaxLaw.StatutoryCases.«CA:6935@RTC6935.1945926»
theorem version : site.anchor = { key := "CA:6935@RTC6935.1945926", digest := "1f8bdc35eeec5b58356cb6effeca1c9660280b6e438fcf602fb2ccd74bb70cbb" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, judgmentForPlaintiff := true, judgmentAgainstFTB := false, rtcCauseOfAction := 0, awardedCents := 10000, status := TaxLaw.CheckCalifornia.TaxpayerStatus.normal, balances := [{ account := TaxLaw.CheckCalifornia.Account.sales, category := TaxLaw.CheckCalifornia.DebtKind.salesUseTax, dueCents := 2000, payable := true }, { account := TaxLaw.CheckCalifornia.Account.sales, category := TaxLaw.CheckCalifornia.DebtKind.interest, dueCents := 200, payable := true }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { creditFirstCents := 2000, refundBalanceCents := 8000, refundTo := TaxLaw.CheckCalifornia.TaxRecipient.plaintiff, thisSectionRequiresTreasurerOnControllerWarrant := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6935@RTC6935.1945926»
theorem «CA:6935@RTC6935.1945926» : Checked TaxLaw.StatutoryCases.«CA:6935@RTC6935.1945926» Registered.positions6367 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6935@RTC6935.1945926».rule.agrees⟩

namespace «CA:6937@RTC6937.194136»
def site := TaxLaw.StatutoryCases.«CA:6937@RTC6937.194136»
theorem version : site.anchor = { key := "CA:6937@RTC6937.194136", digest := "069c43e533d19e26682d21e67af978a9e6f0d5e938d4fd4b87ed89aa2fa67943" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, defendant := TaxLaw.CheckCalifornia.DefendantAuthority.taxAgency, recoveryOfPaidItem := some (TaxLaw.CheckCalifornia.PaidItem.tax), rtcCauseOfAction := 0, payerId := 1, broughtById := 2, inNameOfId := 2, assignments := [{ assigneeId := 2, acquiredUnderlyingBusiness := false, succeededToInterestByAcquisition := false }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { assigneeBar := true, separateOtherPayerBar := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6937@RTC6937.194136»
theorem «CA:6937@RTC6937.194136» : Checked TaxLaw.StatutoryCases.«CA:6937@RTC6937.194136» Registered.positions6369 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6937@RTC6937.194136».rule.agrees⟩

namespace «CA:6962@RTC6962.194136»
def site := TaxLaw.StatutoryCases.«CA:6962@RTC6962.194136»
theorem version : site.anchor = { key := "CA:6962@RTC6962.194136", digest := "60b3727ccc3e50f56d74a6c26dcb7b34ebb8069d264cc169458b9fa17ffb0f5d" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.trialInSacramento)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6962@RTC6962.194136»
theorem «CA:6962@RTC6962.194136» : Checked TaxLaw.StatutoryCases.«CA:6962@RTC6962.194136» Registered.positions6371 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6962@RTC6962.194136».rule.agrees⟩

namespace «CA:6963@RTC6963.194136»
def site := TaxLaw.StatutoryCases.«CA:6963@RTC6963.194136»
theorem version : site.anchor = { key := "CA:6963@RTC6963.194136", digest := "258d471fd3ff9b053b65835cd8c7b37b1334dd45b9b6124f0890ab482b901c90" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralMustProsecuteCivilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:6963@RTC6963.194136»
theorem «CA:6963@RTC6963.194136» : Checked TaxLaw.StatutoryCases.«CA:6963@RTC6963.194136» Registered.positions6372 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:6963@RTC6963.194136».rule.agrees⟩

namespace «CA:7051.3@RTC7051.3.20262319»
def site := TaxLaw.StatutoryCases.«CA:7051.3@RTC7051.3.20262319»
theorem version : site.anchor = { key := "CA:7051.3@RTC7051.3.20262319", digest := "c2d98653e5e99b0cf6df2ce3ae4f7a6836da98b92bf6bfdfd5e101f3ef63185b" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7051.3@RTC7051.3.20262319»
theorem «CA:7051.3@RTC7051.3.20262319» : Checked TaxLaw.StatutoryCases.«CA:7051.3@RTC7051.3.20262319» Registered.positions6381 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7051.3@RTC7051.3.20262319».rule.agrees⟩

namespace «CA:7058@RTC7058.1974610»
def site := TaxLaw.StatutoryCases.«CA:7058@RTC7058.1974610»
theorem version : site.anchor = { key := "CA:7058@RTC7058.1974610", digest := "3ea6beae6bbb542d8c198c4b55af1628ff46ba851dce188084c092bc9c717dc8" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, noticeRequiredInPart := true, partProvidesForMailOrService := true, specificMethodOtherwiseRequired := false, administrativeOrCourtProceeding := true, certifyingParty := TaxLaw.CheckCalifornia.Officer.agencyEmployee, methodStatedOnCertificate := TaxLaw.CheckCalifornia.Delivery.mail }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { primaFacieProofOfFactAndRegularity := true, mayMailOrServePersonallyLikeDeficiencyNotice := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7058@RTC7058.1974610»
theorem «CA:7058@RTC7058.1974610» : Checked TaxLaw.StatutoryCases.«CA:7058@RTC7058.1974610» Registered.positions6393 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7058@RTC7058.1974610».rule.agrees⟩

namespace «CA:7076.1@RTC7076.1.2003871»
def site := TaxLaw.StatutoryCases.«CA:7076.1@RTC7076.1.2003871»
theorem version : site.anchor = { key := "CA:7076.1@RTC7076.1.2003871", digest := "1b18937680c656605d02c24d43ef2ef57e7c36f0c359290b735fe125703d4e42" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, charge := TaxLaw.CheckCalifornia.AuditCharge.taxedUnderPart, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7076.1@RTC7076.1.2003871»
theorem «CA:7076.1@RTC7076.1.2003871» : Checked TaxLaw.StatutoryCases.«CA:7076.1@RTC7076.1.2003871» Registered.positions6402 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7076.1@RTC7076.1.2003871».rule.agrees⟩

namespace «CA:7076.2@RTC7076.2.2003871»
def site := TaxLaw.StatutoryCases.«CA:7076.2@RTC7076.2.2003871»
theorem version : site.anchor = { key := "CA:7076.2@RTC7076.2.2003871", digest := "6b543e0e0169a1be6e13b241f6fdb9e2b354d7f51e00ef9f47e76e1cecef35fe" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, selectedByAgency := true, additionalCriteriaImposed := false, agencyIdentified := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactions, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionSchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], examinedForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records, TaxLaw.CheckCalifornia.AuditMaterial.equipment], madeAvailableForVerification := [TaxLaw.CheckCalifornia.AuditMaterial.computations] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { agencyMustIdentify := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactions, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionSchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], participantMustReviewForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records, TaxLaw.CheckCalifornia.AuditMaterial.equipment], participantMustMakeAvailable := [TaxLaw.CheckCalifornia.AuditMaterial.computations, TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records, TaxLaw.CheckCalifornia.AuditMaterial.equipment], agencyRequirementsIdentified := true, examinationComplete := true, disclosureComplete := false, sameInformationRequiredInOtherAudits := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7076.2@RTC7076.2.2003871»
theorem «CA:7076.2@RTC7076.2.2003871» : Checked TaxLaw.StatutoryCases.«CA:7076.2@RTC7076.2.2003871» Registered.positions6403 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7076.2@RTC7076.2.2003871».rule.agrees⟩

namespace «CA:7076.3@RTC7076.3.2003871»
def site := TaxLaw.StatutoryCases.«CA:7076.3@RTC7076.3.2003871»
theorem version : site.anchor = { key := "CA:7076.3@RTC7076.3.2003871", digest := "b2f2db13542c2328d1cb98ada0ebb710db7387c3d0aa13bf9927ce3742052db6" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, assertedPowerUnderRTC := 7054, requested := TaxLaw.CheckCalifornia.AuditMaterial.records }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ReservedPower.managedAuditDoesNotLimitExamination 7054)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7076.3@RTC7076.3.2003871»
theorem «CA:7076.3@RTC7076.3.2003871» : Checked TaxLaw.StatutoryCases.«CA:7076.3@RTC7076.3.2003871» Registered.positions6404 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7076.3@RTC7076.3.2003871».rule.agrees⟩

namespace «CA:7076.4@RTC7076.4.2003871»
def site := TaxLaw.StatutoryCases.«CA:7076.4@RTC7076.4.2003871»
theorem version : site.anchor = { key := "CA:7076.4@RTC7076.4.2003871", digest := "df318fb5c0e1fc70019aeaf750d851f5e6a398a9660596c5ca8c9b7c1aa4814d" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, beganManagedAudit := true, completed := true, verifiedByAgency := true, agreementVoidedByAgency := false, failedRequirementNumbers := [], periodStart := 1, periodEnd := 90, liabilityDay := 90, unpaidCents := 10000, ordinaryAnnualBasisPoints := 900, instructedPaymentStart := 95, instructedPaymentEnd := 105 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { reducedRateHalfBasisPoints := some 900, mustPayLiabilityAndInterestWithin := some (95, 105), agencyMayResumeExaminationUnderLaw := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7076.4@RTC7076.4.2003871»
theorem «CA:7076.4@RTC7076.4.2003871» : Checked TaxLaw.StatutoryCases.«CA:7076.4@RTC7076.4.2003871» Registered.positions6405 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7076.4@RTC7076.4.2003871».rule.agrees⟩

namespace «CA:7076@RTC7076.2003871»
def site := TaxLaw.StatutoryCases.«CA:7076@RTC7076.2003871»
theorem version : site.anchor = { key := "CA:7076@RTC7076.2003871", digest := "bc1d7718aba85162035a8084278cbb241cfa49cdd274008b26922df91d75efa5" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.sales, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, charge := TaxLaw.CheckCalifornia.AuditCharge.taxedUnderPart, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7076@RTC7076.2003871»
theorem «CA:7076@RTC7076.2003871» : Checked TaxLaw.StatutoryCases.«CA:7076@RTC7076.2003871» Registered.positions6406 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7076@RTC7076.2003871».rule.agrees⟩

namespace «CA:7080@RTC7080.198815741»
def site := TaxLaw.StatutoryCases.«CA:7080@RTC7080.198815741»
theorem version : site.anchor = { key := "CA:7080@RTC7080.198815741", digest := "36103167941bde36dd0075b515538e5a9a8a158dcb060bac9c148126e5298aac" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 1, Chapter 8, Article 3", designation := "The Harris-Katz California Taxpayers’ Bill of Rights" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7080@RTC7080.198815741»
theorem «CA:7080@RTC7080.198815741» : Checked TaxLaw.StatutoryCases.«CA:7080@RTC7080.198815741» Registered.positions6410 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7080@RTC7080.198815741».rule.agrees⟩

namespace «CA:7200@RTC7200.19551311»
def site := TaxLaw.StatutoryCases.«CA:7200@RTC7200.19551311»
theorem version : site.anchor = { key := "CA:7200@RTC7200.19551311", digest := "2acbfe66e90c167e3d1f9da9a88256b05e2cb3ea87782e277aa833a3adb3c3e5" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 1.5", designation := "Bradley-Burns Uniform Local Sales and Use Tax Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7200@RTC7200.19551311»
theorem «CA:7200@RTC7200.19551311» : Checked TaxLaw.StatutoryCases.«CA:7200@RTC7200.19551311» Registered.positions6459 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7200@RTC7200.19551311».rule.agrees⟩

namespace «CA:7202.1@RTC7202.1.20262320»
def site := TaxLaw.StatutoryCases.«CA:7202.1@RTC7202.1.20262320»
theorem version : site.anchor = { key := "CA:7202.1@RTC7202.1.20262320", digest := "5425d91d085497a343a120bb67145af7f4cd26ccb639c1c018798c355970642d" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7202.1@RTC7202.1.20262320»
theorem «CA:7202.1@RTC7202.1.20262320» : Checked TaxLaw.StatutoryCases.«CA:7202.1@RTC7202.1.20262320» Registered.positions6461 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7202.1@RTC7202.1.20262320».rule.agrees⟩

namespace «CA:7221@RTC7221.19977024»
def site := TaxLaw.StatutoryCases.«CA:7221@RTC7221.19977024»
theorem version : site.anchor = { key := "CA:7221@RTC7221.19977024", digest := "a91d8d2e500ba406ea750bd6363dad175d295f23e5e5596d35ad800708f7d519" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 1.5, Chapter 2", designation := "Bradley-Burns Bill of Rights" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7221@RTC7221.19977024»
theorem «CA:7221@RTC7221.19977024» : Checked TaxLaw.StatutoryCases.«CA:7221@RTC7221.19977024» Registered.positions6487 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7221@RTC7221.19977024».rule.agrees⟩

namespace «CA:7251@RTC7251.196924»
def site := TaxLaw.StatutoryCases.«CA:7251@RTC7251.196924»
theorem version : site.anchor = { key := "CA:7251@RTC7251.196924", digest := "97f17cb34b6675ef7a84b9e73603632dbf3904ef21b439c1c2572f29265d15a6" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 1.6", designation := "Transactions and Use Tax Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7251@RTC7251.196924»
theorem «CA:7251@RTC7251.196924» : Checked TaxLaw.StatutoryCases.«CA:7251@RTC7251.196924» Registered.positions6506 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7251@RTC7251.196924».rule.agrees⟩

namespace «CA:7254@RTC7254.20262321»
def site := TaxLaw.StatutoryCases.«CA:7254@RTC7254.20262321»
theorem version : site.anchor = { key := "CA:7254@RTC7254.20262321", digest := "7070feda73839d9a03f5fd013d382198589fd184319240e79de446a6d72b5e53" } := rfl
def input : site.rule.Facts := { year := 2025, month := 12, day := 31 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7254@RTC7254.20262321»
theorem «CA:7254@RTC7254.20262321» : Checked TaxLaw.StatutoryCases.«CA:7254@RTC7254.20262321» Registered.positions6509 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7254@RTC7254.20262321».rule.agrees⟩

namespace «CA:7284.8@RTC7284.8.2018611»
def site := TaxLaw.StatutoryCases.«CA:7284.8@RTC7284.8.2018611»
theorem version : site.anchor = { key := "CA:7284.8@RTC7284.8.2018611", digest := "82d06fd2c068a928a70343d524e8d57662f8f4107aafaeb1ef9bd88e282c3aa2" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 1.7, Chapter 1.8", designation := "Keep Groceries Affordable Act of 2018" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7284.8@RTC7284.8.2018611»
theorem «CA:7284.8@RTC7284.8.2018611» : Checked TaxLaw.StatutoryCases.«CA:7284.8@RTC7284.8.2018611» Registered.positions6555 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7284.8@RTC7284.8.2018611».rule.agrees⟩

namespace «CA:7301@RTC7301.200010532»
def site := TaxLaw.StatutoryCases.«CA:7301@RTC7301.200010532»
theorem version : site.anchor = { key := "CA:7301@RTC7301.200010532", digest := "69761b5123d0f825457db75cf63ebed5ee93beb899be680a345485585df813ed" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 2", designation := "Motor Vehicle Fuel Tax Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7301@RTC7301.200010532»
theorem «CA:7301@RTC7301.200010532» : Checked TaxLaw.StatutoryCases.«CA:7301@RTC7301.200010532» Registered.positions6664 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7301@RTC7301.200010532».rule.agrees⟩

namespace «CA:741@RTC741.1976877»
def site := TaxLaw.StatutoryCases.«CA:741@RTC741.1976877»
theorem version : site.anchor = { key := "CA:741@RTC741.1976877", digest := "e95403df8c78e62915831890d4426ae7179823f9e98ffc84135a681383b34f89" } := rfl
def input : site.rule.Facts := { kind := TaxLaw.CheckCalifornia.RequestKind.unitaryReassessment, written := true, specificCorrectionOrAdjustmentGrounds := true, deliveredToSacramentoHeadquarters := true, contestsTotalUnitaryValue := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.BoardResponse.statutoryFormMet)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:741@RTC741.1976877»
theorem «CA:741@RTC741.1976877» : Checked TaxLaw.StatutoryCases.«CA:741@RTC741.1976877» Registered.positions6756 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:741@RTC741.1976877».rule.agrees⟩

namespace «CA:747@RTC747.1976877»
def site := TaxLaw.StatutoryCases.«CA:747@RTC747.1976877»
theorem version : site.anchor = { key := "CA:747@RTC747.1976877", digest := "1052127f66254aff263a23a8f28bcda5e916478e9cd541122bf8b2df088c467a" } := rfl
def input : site.rule.Facts := { kind := TaxLaw.CheckCalifornia.RequestKind.correctionOfAllocation, written := true, specificCorrectionOrAdjustmentGrounds := true, deliveredToSacramentoHeadquarters := true, contestsTotalUnitaryValue := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.BoardResponse.statutoryFormMet)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:747@RTC747.1976877»
theorem «CA:747@RTC747.1976877» : Checked TaxLaw.StatutoryCases.«CA:747@RTC747.1976877» Registered.positions6767 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:747@RTC747.1976877».rule.agrees⟩

namespace «CA:7493@RTC7493.2000105310»
def site := TaxLaw.StatutoryCases.«CA:7493@RTC7493.2000105310»
theorem version : site.anchor = { key := "CA:7493@RTC7493.2000105310", digest := "c813be22af1c4ea9ad97c0507abfd5852dc525bf78bb38fd87df2bc60780a03e" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.licenseRefusalHearing, recipient := TaxLaw.CheckCalifornia.NoticeParty.applicant, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7493@RTC7493.2000105310»
theorem «CA:7493@RTC7493.2000105310» : Checked TaxLaw.StatutoryCases.«CA:7493@RTC7493.2000105310» Registered.positions6773 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7493@RTC7493.2000105310».rule.agrees⟩

namespace «CA:7659.91@RTC7659.91.200125113»
def site := TaxLaw.StatutoryCases.«CA:7659.91@RTC7659.91.200125113»
theorem version : site.anchor = { key := "CA:7659.91@RTC7659.91.200125113", digest := "07b442f616babbcbc1b3bae74b460368bdff71cf46be09d0764e79d0524437a5" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, penaltySection := "7659.9", penaltySubdivision := "e", reliefSought := true, filedFactualStatementUnderPenaltyOfPerjury := true, agencyFoundReasonableCause := true, agencyFoundCircumstancesBeyondControl := true, agencyFoundOrdinaryCare := true, agencyFoundAbsenceOfWillfulNeglect := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustRelieveOnAgencyFindings := true, swornFactualStatementStillDueUnderThisSection := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7659.91@RTC7659.91.200125113»
theorem «CA:7659.91@RTC7659.91.200125113» : Checked TaxLaw.StatutoryCases.«CA:7659.91@RTC7659.91.200125113» Registered.positions6854 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7659.91@RTC7659.91.200125113».rule.agrees⟩

namespace «CA:7662@RTC7662.2000105312»
def site := TaxLaw.StatutoryCases.«CA:7662@RTC7662.2000105312»
theorem version : site.anchor = { key := "CA:7662@RTC7662.2000105312", digest := "9f2dc979d69ce6c25871873683fff94a53f03be0c975ce9375e9a4d66a6dce03" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, party := TaxLaw.CheckCalifornia.OmissionParty.supplier, requiredReturnOrReport := TaxLaw.CheckCalifornia.FilingStatus.neglectedOrRefused, cause := { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := true, intentToDefraud := true, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }, assessedTaxOrFeeCents := 10001, otherNonPenaltyAmountRequiredCents := 0 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { additionalHundredthsOfCent := 250025, cumulativeWithBasePenaltyUnderRTC := 7660 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7662@RTC7662.2000105312»
theorem «CA:7662@RTC7662.2000105312» : Checked TaxLaw.StatutoryCases.«CA:7662@RTC7662.2000105312» Registered.positions6861 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7662@RTC7662.2000105312».rule.agrees⟩

namespace «CA:7663@RTC7663.2000105312»
def site := TaxLaw.StatutoryCases.«CA:7663@RTC7663.2000105312»
theorem version : site.anchor = { key := "CA:7663@RTC7663.2000105312", digest := "57e5111afc9bac50609cd6ae536538ca91cfcb9b9cc52c7506349eb3f4bd53b3" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.nonfilingEstimate, recipient := TaxLaw.CheckCalifornia.NoticeParty.fuelSupplier, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [TaxLaw.CheckCalifornia.ServiceComponent.estimate, TaxLaw.CheckCalifornia.ServiceComponent.tax, TaxLaw.CheckCalifornia.ServiceComponent.penalty], servePromptlyAfterDetermination := true, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7663@RTC7663.2000105312»
theorem «CA:7663@RTC7663.2000105312» : Checked TaxLaw.StatutoryCases.«CA:7663@RTC7663.2000105312» Registered.positions6862 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7663@RTC7663.2000105312».rule.agrees⟩

namespace «CA:7671@RTC7671.202449917»
def site := TaxLaw.StatutoryCases.«CA:7671@RTC7671.202449917»
theorem version : site.anchor = { key := "CA:7671@RTC7671.202449917", digest := "dcabb3712d08e3df447e34a54e66d11bd85757ddae5e8a3ad9f7a5d39b77c9dd" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.deficiency, recipient := TaxLaw.CheckCalifornia.NoticeParty.fuelSupplier, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [TaxLaw.CheckCalifornia.ServiceComponent.determination], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7671@RTC7671.202449917»
theorem «CA:7671@RTC7671.202449917» : Checked TaxLaw.StatutoryCases.«CA:7671@RTC7671.202449917» Registered.positions6864 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7671@RTC7671.202449917».rule.agrees⟩

namespace «CA:7672@RTC7672.2000105312»
def site := TaxLaw.StatutoryCases.«CA:7672@RTC7672.2000105312»
theorem version : site.anchor = { key := "CA:7672@RTC7672.2000105312", digest := "72e9e1ec79a0cf56f45751131dc39511089983fb701e7aa39258041795e8e4f9" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, determinationOrAssessmentMade := true, commissionerProposalSection := none, deficiencyComponentsCents := [(1, { negligentOrNeglectful := true, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }), (9999, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false })], firstSalesAudit := false, evidenceExcludesGoodFaithReasonableReportingBelief := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { hundredthsOfCent := 100000, expresslyCumulative := false, regulation1703GenerallyOmitOnFirstAudit := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7672@RTC7672.2000105312»
theorem «CA:7672@RTC7672.2000105312» : Checked TaxLaw.StatutoryCases.«CA:7672@RTC7672.2000105312» Registered.positions6865 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7672@RTC7672.2000105312».rule.agrees⟩

namespace «CA:7673@RTC7673.2000105312»
def site := TaxLaw.StatutoryCases.«CA:7673@RTC7673.2000105312»
theorem version : site.anchor = { key := "CA:7673@RTC7673.2000105312", digest := "52aa278e25bd01f60caea7667559ff76d8bf522d544f1a10768cce1d874618ab" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, determinationOrAssessmentMade := true, commissionerProposalSection := none, deficiencyComponentsCents := [(1, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := true, intentToDefraud := true, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }), (9999, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false })], firstSalesAudit := false, evidenceExcludesGoodFaithReasonableReportingBelief := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { hundredthsOfCent := 250000, expresslyCumulative := false, regulation1703GenerallyOmitOnFirstAudit := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7673@RTC7673.2000105312»
theorem «CA:7673@RTC7673.2000105312» : Checked TaxLaw.StatutoryCases.«CA:7673@RTC7673.2000105312» Registered.positions6866 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7673@RTC7673.2000105312».rule.agrees⟩

namespace «CA:7707@RTC7707.2000105312»
def site := TaxLaw.StatutoryCases.«CA:7707@RTC7707.2000105312»
theorem version : site.anchor = { key := "CA:7707@RTC7707.2000105312", digest := "e9ea598063074c5c50562d6f07e400a727a6db1bef728bccab4ea486a3972054" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.jeopardyArticle, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7707@RTC7707.2000105312»
theorem «CA:7707@RTC7707.2000105312» : Checked TaxLaw.StatutoryCases.«CA:7707@RTC7707.2000105312» Registered.positions6881 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7707@RTC7707.2000105312».rule.agrees⟩

namespace «CA:7710.5@RTC7710.5.2000105312»
def site := TaxLaw.StatutoryCases.«CA:7710.5@RTC7710.5.2000105312»
theorem version : site.anchor = { key := "CA:7710.5@RTC7710.5.2000105312", digest := "139a9f394a32c48103fec4a4defc0fb542d298df547b881d3fc9bce104fefefe" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, kind := TaxLaw.CheckCalifornia.RequestKind.redetermination, written := true, specificGrounds := true, daysUntilOrderOrDecision := some 1 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { writingAndSpecificGroundsPresent := true, mayAmendToAddGrounds := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7710.5@RTC7710.5.2000105312»
theorem «CA:7710.5@RTC7710.5.2000105312» : Checked TaxLaw.StatutoryCases.«CA:7710.5@RTC7710.5.2000105312» Registered.positions6882 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7710.5@RTC7710.5.2000105312».rule.agrees⟩

namespace «CA:7710@RTC7710.2000105312»
def site := TaxLaw.StatutoryCases.«CA:7710@RTC7710.2000105312»
theorem version : site.anchor = { key := "CA:7710@RTC7710.2000105312", digest := "095e0fb0151939bd85d67d94eeb2d281bed9eb510ef87632713e2fcee472bc91" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 3, role := TaxLaw.CheckCalifornia.NoticeParty.fuelSupplier, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.PetitionDisposition.rightToPetition 132 false false)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7710@RTC7710.2000105312»
theorem «CA:7710@RTC7710.2000105312» : Checked TaxLaw.StatutoryCases.«CA:7710@RTC7710.2000105312» Registered.positions6883 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7710@RTC7710.2000105312».rule.agrees⟩

namespace «CA:7711@RTC7711.2000105312»
def site := TaxLaw.StatutoryCases.«CA:7711@RTC7711.2000105312»
theorem version : site.anchor = { key := "CA:7711@RTC7711.2000105312", digest := "303dca9eee3a51de648a1caa5e1dea779329b744b663616e1a29e4f8d7dd4468" } := rfl
def input : site.rule.Facts := { request := { account := TaxLaw.CheckCalifornia.Account.motorFuel, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 3, role := TaxLaw.CheckCalifornia.NoticeParty.fuelSupplier, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }, noticeIssuedDay := 100, filedDay := 132, oralHearingRequestedInPetition := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustReconsider := true, grantOralHearingWithTimeAndPlaceNoticeDays := some 10, evidenceAndArgumentBeforeBoardOrRepresentative := false, notifyCommissionerToo := false, expresslyWritten := false, noticeMethodUnderRTC := some 7671, mayContinueIfNecessary := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7711@RTC7711.2000105312»
theorem «CA:7711@RTC7711.2000105312» : Checked TaxLaw.StatutoryCases.«CA:7711@RTC7711.2000105312» Registered.positions6885 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7711@RTC7711.2000105312».rule.agrees⟩

namespace «CA:7712@RTC7712.2000105312»
def site := TaxLaw.StatutoryCases.«CA:7712@RTC7712.2000105312»
theorem version : site.anchor = { key := "CA:7712@RTC7712.2000105312", digest := "13b6f2eb268eda8dc876be86fee9697c6ed10d571c6909c80f5212f1380814ac" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, orderOrDecisionOnRedetermination := true, insuranceDeficiencyAssessment := false, addressedToPetitioner := true, recipient := TaxLaw.CheckCalifornia.NoticeParty.fuelSupplier, notice := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 100 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { statutoryFinalityDay := 130, thisSectionMakesResultingAssessmentPayableThen := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7712@RTC7712.2000105312»
theorem «CA:7712@RTC7712.2000105312» : Checked TaxLaw.StatutoryCases.«CA:7712@RTC7712.2000105312» Registered.positions6886 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7712@RTC7712.2000105312».rule.agrees⟩

namespace «CA:7713@RTC7713.2000105312»
def site := TaxLaw.StatutoryCases.«CA:7713@RTC7713.2000105312»
theorem version : site.anchor = { key := "CA:7713@RTC7713.2000105312", digest := "812add7f7c7d097dcd5fce46d796bc3734503b52a1e7aea161a6b2ae857bf68e" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 3, finalDay := 130, consecutiveHolidaysStartingOnFinalDay := 2, principalCents := 50000, paidOrCreditedToPrincipal := [(132, 20000), (133, 30000)], asOfEndOfDay := 140 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { determinationDueInFullOnFinalityDay := 130, lastTimelyPaymentDay := 132, addedPenaltyTenthsOfCent := 30000, remittanceAndCopy := TaxLaw.CheckCalifornia.NoticeRemittance.agencyFurnishesCopyFileWithAgencyPayController }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7713@RTC7713.2000105312»
theorem «CA:7713@RTC7713.2000105312» : Checked TaxLaw.StatutoryCases.«CA:7713@RTC7713.2000105312» Registered.positions6887 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7713@RTC7713.2000105312».rule.agrees⟩

namespace «CA:7864@RTC7864.19741516»
def site := TaxLaw.StatutoryCases.«CA:7864@RTC7864.19741516»
theorem version : site.anchor = { key := "CA:7864@RTC7864.19741516", digest := "84488d8bde7faead06dd7de18c0905267c125bd049b336482222984c2ed281e1" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.collectDelinquency, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.mayAttachUnderCCPTitle6point5Chapter5Without485010Showing)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7864@RTC7864.19741516»
theorem «CA:7864@RTC7864.19741516» : Checked TaxLaw.StatutoryCases.«CA:7864@RTC7864.19741516» Registered.positions6906 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7864@RTC7864.19741516».rule.agrees⟩

namespace «CA:7983@RTC7983.199860913»
def site := TaxLaw.StatutoryCases.«CA:7983@RTC7983.199860913»
theorem version : site.anchor = { key := "CA:7983@RTC7983.199860913", digest := "e99ac429aa1078322537afc39fb99c8218f3f1972dc4f036e774abec1c2cff65" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, debtorIsPartnership := true, writtenAgreement := true, titleToAllBusinessAssetsInPartnershipNameRequired := true, applicantFurnishedToAgencyAt := TaxLaw.CheckCalifornia.FurnishedAt.sellerPermitApplication }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.FirmProtection.preserveCorporations16307cAndD)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:7983@RTC7983.199860913»
theorem «CA:7983@RTC7983.199860913» : Checked TaxLaw.StatutoryCases.«CA:7983@RTC7983.199860913» Registered.positions6929 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:7983@RTC7983.199860913».rule.agrees⟩

namespace «CA:8129@RTC8129.194137»
def site := TaxLaw.StatutoryCases.«CA:8129@RTC8129.194137»
theorem version : site.anchor = { key := "CA:8129@RTC8129.194137", digest := "671728bb26c989f5f1eef3ed199ee877b4aa105ebab234e5a0f36cf0df804f1c" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, kind := TaxLaw.CheckCalifornia.RequestKind.taxRefund, inWriting := true, identifiesSpecificGrounds := true, signature := TaxLaw.CheckCalifornia.Signature.claimant, classMembers := [] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ClaimForm.meetsThisSectionsForm)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8129@RTC8129.194137»
theorem «CA:8129@RTC8129.194137» : Checked TaxLaw.StatutoryCases.«CA:8129@RTC8129.194137» Registered.positions6952 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8129@RTC8129.194137».rule.agrees⟩

namespace «CA:8131@RTC8131.19984202»
def site := TaxLaw.StatutoryCases.«CA:8131@RTC8131.19984202»
theorem version : site.anchor = { key := "CA:8131@RTC8131.19984202", digest := "4c3ce92344fe430a911d3a96ffd7182443c863f73baa6b208f4fa253595d5cc6" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, overpaidCents := 2100, insurerOrSurplusLineBroker := true, agencyFoundIntentional := false, agencyFoundCareless := false, agencyFoundOutsideBonaFideOrderlyDischargeOfReasonablySupposedLiability := false, filedRefundClaim := true, claimantRequestedDeferral := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { allInterestOnOverpaymentForbidden := false, mayConditionDeferralOnWaiverLimitedToRequestedPeriod := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8131@RTC8131.19984202»
theorem «CA:8131@RTC8131.19984202» : Checked TaxLaw.StatutoryCases.«CA:8131@RTC8131.19984202» Registered.positions6954 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8131@RTC8131.19984202».rule.agrees⟩

namespace «CA:8146@RTC8146.2000105336»
def site := TaxLaw.StatutoryCases.«CA:8146@RTC8146.2000105336»
theorem version : site.anchor = { key := "CA:8146@RTC8146.2000105336", digest := "c986ccf3296c3c2bb261312def8fc6523c3019a6025ec272ebddb5ccdc5e7777" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, defendant := TaxLaw.CheckCalifornia.ProcessDefendant.state, conduct := TaxLaw.CheckCalifornia.Restraint.collectTax, agencyDeterminedTax := true, collectingPropertyTaxInBankruptcy := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { thisSectionForbidsIssuingRestraint := true, countyMayRequestReasonableAttorneyFees := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8146@RTC8146.2000105336»
theorem «CA:8146@RTC8146.2000105336» : Checked TaxLaw.StatutoryCases.«CA:8146@RTC8146.2000105336» Registered.positions6955 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8146@RTC8146.2000105336».rule.agrees⟩

namespace «CA:8150@RTC8150.2000105337»
def site := TaxLaw.StatutoryCases.«CA:8150@RTC8150.2000105337»
theorem version : site.anchor = { key := "CA:8150@RTC8150.2000105337", digest := "4dc2c5f6d06f867ccf71affefb159a66e154292611e9611ed20da130a0d3abc2" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, judgmentForPlaintiff := true, judgmentAgainstFTB := false, rtcCauseOfAction := 0, awardedCents := 10000, status := TaxLaw.CheckCalifornia.TaxpayerStatus.normal, balances := [{ account := TaxLaw.CheckCalifornia.Account.motorFuel, category := TaxLaw.CheckCalifornia.DebtKind.otherTax, dueCents := 2000, payable := true }, { account := TaxLaw.CheckCalifornia.Account.motorFuel, category := TaxLaw.CheckCalifornia.DebtKind.interest, dueCents := 200, payable := true }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { creditFirstCents := 2000, refundBalanceCents := 8000, refundTo := TaxLaw.CheckCalifornia.TaxRecipient.plaintiff, thisSectionRequiresTreasurerOnControllerWarrant := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8150@RTC8150.2000105337»
theorem «CA:8150@RTC8150.2000105337» : Checked TaxLaw.StatutoryCases.«CA:8150@RTC8150.2000105337» Registered.positions6960 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8150@RTC8150.2000105337».rule.agrees⟩

namespace «CA:8152@RTC8152.2000105338»
def site := TaxLaw.StatutoryCases.«CA:8152@RTC8152.2000105338»
theorem version : site.anchor = { key := "CA:8152@RTC8152.2000105338", digest := "40404cf2d4a5345d5167e8509179a80a422bb231ff1d453e800b3ee5c5e8dc24" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, defendant := TaxLaw.CheckCalifornia.DefendantAuthority.treasurer, recoveryOfPaidItem := some (TaxLaw.CheckCalifornia.PaidItem.tax), rtcCauseOfAction := 0, payerId := 1, broughtById := 2, inNameOfId := 2, assignments := [{ assigneeId := 2, acquiredUnderlyingBusiness := false, succeededToInterestByAcquisition := false }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { assigneeBar := true, separateOtherPayerBar := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8152@RTC8152.2000105338»
theorem «CA:8152@RTC8152.2000105338» : Checked TaxLaw.StatutoryCases.«CA:8152@RTC8152.2000105338» Registered.positions6962 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8152@RTC8152.2000105338».rule.agrees⟩

namespace «CA:8172@RTC8172.199860915»
def site := TaxLaw.StatutoryCases.«CA:8172@RTC8172.199860915»
theorem version : site.anchor = { key := "CA:8172@RTC8172.199860915", digest := "d3db85d82ea036a896ac2340245ba6f921eb768ec491084018c8a0558c2720ec" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.CourtEffect.courtMayOrderVenueChange)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8172@RTC8172.199860915»
theorem «CA:8172@RTC8172.199860915» : Checked TaxLaw.StatutoryCases.«CA:8172@RTC8172.199860915» Registered.positions6964 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8172@RTC8172.199860915».rule.agrees⟩

namespace «CA:8173@RTC8173.199860916»
def site := TaxLaw.StatutoryCases.«CA:8173@RTC8173.199860916»
theorem version : site.anchor = { key := "CA:8173@RTC8173.199860916", digest := "b31aac259964a712070959cb7dcfcbf3b896a9f886e946568e15f8e94848378b" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralMustProsecuteCivilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8173@RTC8173.199860916»
theorem «CA:8173@RTC8173.199860916» : Checked TaxLaw.StatutoryCases.«CA:8173@RTC8173.199860916» Registered.positions6965 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8173@RTC8173.199860916».rule.agrees⟩

namespace «CA:8256@RTC8256.1974610»
def site := TaxLaw.StatutoryCases.«CA:8256@RTC8256.1974610»
theorem version : site.anchor = { key := "CA:8256@RTC8256.1974610", digest := "d0d963454d218e58324ed6138f98613e4288b1b4e7faa3f0f83feed78a1f905f" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, noticeRequiredInPart := true, partProvidesForMailOrService := true, specificMethodOtherwiseRequired := false, administrativeOrCourtProceeding := true, certifyingParty := TaxLaw.CheckCalifornia.Officer.agencyEmployee, methodStatedOnCertificate := TaxLaw.CheckCalifornia.Delivery.mail }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { primaFacieProofOfFactAndRegularity := true, mayMailOrServePersonallyLikeDeficiencyNotice := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8256@RTC8256.1974610»
theorem «CA:8256@RTC8256.1974610» : Checked TaxLaw.StatutoryCases.«CA:8256@RTC8256.1974610» Registered.positions6974 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8256@RTC8256.1974610».rule.agrees⟩

namespace «CA:8258.1@RTC8258.1.20141052»
def site := TaxLaw.StatutoryCases.«CA:8258.1@RTC8258.1.20141052»
theorem version : site.anchor = { key := "CA:8258.1@RTC8258.1.20141052", digest := "aa4504182e7cdba176386461a7391d0764b01a6107ef0c804945bd46520d8660" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, charge := TaxLaw.CheckCalifornia.AuditCharge.taxedUnderPart, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8258.1@RTC8258.1.20141052»
theorem «CA:8258.1@RTC8258.1.20141052» : Checked TaxLaw.StatutoryCases.«CA:8258.1@RTC8258.1.20141052» Registered.positions6976 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8258.1@RTC8258.1.20141052».rule.agrees⟩

namespace «CA:8258.2@RTC8258.2.20141053»
def site := TaxLaw.StatutoryCases.«CA:8258.2@RTC8258.2.20141053»
theorem version : site.anchor = { key := "CA:8258.2@RTC8258.2.20141053", digest := "8cff5822d8226ed8cf730d2e409968ec3444ee7c41de200e6ed771d925e44188" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, selectedByAgency := true, additionalCriteriaImposed := false, agencyIdentified := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactions, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionSchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], examinedForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], madeAvailableForVerification := [TaxLaw.CheckCalifornia.AuditMaterial.computations] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { agencyMustIdentify := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactions, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionSchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], participantMustReviewForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], participantMustMakeAvailable := [TaxLaw.CheckCalifornia.AuditMaterial.computations, TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.records], agencyRequirementsIdentified := true, examinationComplete := true, disclosureComplete := false, sameInformationRequiredInOtherAudits := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8258.2@RTC8258.2.20141053»
theorem «CA:8258.2@RTC8258.2.20141053» : Checked TaxLaw.StatutoryCases.«CA:8258.2@RTC8258.2.20141053» Registered.positions6977 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8258.2@RTC8258.2.20141053».rule.agrees⟩

namespace «CA:8258.3@RTC8258.3.20141054»
def site := TaxLaw.StatutoryCases.«CA:8258.3@RTC8258.3.20141054»
theorem version : site.anchor = { key := "CA:8258.3@RTC8258.3.20141054", digest := "2716f1e1e597b6b6331c6955cd6dc9f388f36dcebbc94fa23a04f860b5db2125" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, assertedPowerUnderRTC := 8253, requested := TaxLaw.CheckCalifornia.AuditMaterial.records }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ReservedPower.managedAuditDoesNotLimitExamination 8253)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8258.3@RTC8258.3.20141054»
theorem «CA:8258.3@RTC8258.3.20141054» : Checked TaxLaw.StatutoryCases.«CA:8258.3@RTC8258.3.20141054» Registered.positions6978 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8258.3@RTC8258.3.20141054».rule.agrees⟩

namespace «CA:8258.4@RTC8258.4.20141055»
def site := TaxLaw.StatutoryCases.«CA:8258.4@RTC8258.4.20141055»
theorem version : site.anchor = { key := "CA:8258.4@RTC8258.4.20141055", digest := "cd6fb7ab7395368e42cdecb961dbdaa3bd00b5618c5bcb40d8f51d76a4cef536" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, beganManagedAudit := true, completed := true, verifiedByAgency := true, agreementVoidedByAgency := false, failedRequirementNumbers := [], periodStart := 1, periodEnd := 90, liabilityDay := 90, unpaidCents := 10000, ordinaryAnnualBasisPoints := 900, instructedPaymentStart := 95, instructedPaymentEnd := 105 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { reducedRateHalfBasisPoints := some 900, mustPayLiabilityAndInterestWithin := some (95, 105), agencyMayResumeExaminationUnderLaw := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8258.4@RTC8258.4.20141055»
theorem «CA:8258.4@RTC8258.4.20141055» : Checked TaxLaw.StatutoryCases.«CA:8258.4@RTC8258.4.20141055» Registered.positions6979 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8258.4@RTC8258.4.20141055».rule.agrees⟩

namespace «CA:8258@RTC8258.20141051»
def site := TaxLaw.StatutoryCases.«CA:8258@RTC8258.20141051»
theorem version : site.anchor = { key := "CA:8258@RTC8258.20141051", digest := "c52c9a1050b3e22ff31f932fff718dbf1d2fc7f178912b5195102185703e165f" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.motorFuel, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, charge := TaxLaw.CheckCalifornia.AuditCharge.taxedUnderPart, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8258@RTC8258.20141051»
theorem «CA:8258@RTC8258.20141051» : Checked TaxLaw.StatutoryCases.«CA:8258@RTC8258.20141051» Registered.positions6980 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8258@RTC8258.20141051».rule.agrees⟩

namespace «CA:8601@RTC8601.194138»
def site := TaxLaw.StatutoryCases.«CA:8601@RTC8601.194138»
theorem version : site.anchor = { key := "CA:8601@RTC8601.194138", digest := "e81190e0af3d77cf2c7fb9e0137983c4185c2452935c4829546914a6f965b0c9" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.assignedName
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "RTC, Division 2, Part 3", designation := "Use Fuel Tax Law" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8601@RTC8601.194138»
theorem «CA:8601@RTC8601.194138» : Checked TaxLaw.StatutoryCases.«CA:8601@RTC8601.194138» Registered.positions7058 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8601@RTC8601.194138».rule.agrees⟩

namespace «CA:8761@RTC8761.200092311»
def site := TaxLaw.StatutoryCases.«CA:8761@RTC8761.200092311»
theorem version : site.anchor = { key := "CA:8761@RTC8761.200092311", digest := "b0fb1cf29705516790952aa93b28fd36f540f6d9541a5826c13598ef399563ed" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, penaltySection := "8760", penaltySubdivision := "e", reliefSought := true, filedFactualStatementUnderPenaltyOfPerjury := true, agencyFoundReasonableCause := true, agencyFoundCircumstancesBeyondControl := true, agencyFoundOrdinaryCare := true, agencyFoundAbsenceOfWillfulNeglect := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustRelieveOnAgencyFindings := true, swornFactualStatementStillDueUnderThisSection := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8761@RTC8761.200092311»
theorem «CA:8761@RTC8761.200092311» : Checked TaxLaw.StatutoryCases.«CA:8761@RTC8761.200092311» Registered.positions7126 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8761@RTC8761.200092311».rule.agrees⟩

namespace «CA:8779@RTC8779.19572129»
def site := TaxLaw.StatutoryCases.«CA:8779@RTC8779.19572129»
theorem version : site.anchor = { key := "CA:8779@RTC8779.19572129", digest := "f20d9c3fd8b485231bd65c1528e115305767b4bd32743f566f33b185455a59cb" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, determinationOrAssessmentMade := true, commissionerProposalSection := none, deficiencyComponentsCents := [(1, { negligentOrNeglectful := true, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }), (9999, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false })], firstSalesAudit := false, evidenceExcludesGoodFaithReasonableReportingBelief := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { hundredthsOfCent := 100000, expresslyCumulative := false, regulation1703GenerallyOmitOnFirstAudit := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8779@RTC8779.19572129»
theorem «CA:8779@RTC8779.19572129» : Checked TaxLaw.StatutoryCases.«CA:8779@RTC8779.19572129» Registered.positions7132 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8779@RTC8779.19572129».rule.agrees⟩

namespace «CA:8780@RTC8780.19572129»
def site := TaxLaw.StatutoryCases.«CA:8780@RTC8780.19572129»
theorem version : site.anchor = { key := "CA:8780@RTC8780.19572129", digest := "77a2bf1b01d74ba5b73b9f702480536cecbc2c7a060a01db510be1f01c79d236" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, determinationOrAssessmentMade := true, commissionerProposalSection := none, deficiencyComponentsCents := [(1, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := true, intentToDefraud := true, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }), (9999, { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := false, intentToDefraud := false, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false })], firstSalesAudit := false, evidenceExcludesGoodFaithReasonableReportingBelief := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { hundredthsOfCent := 250000, expresslyCumulative := false, regulation1703GenerallyOmitOnFirstAudit := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8780@RTC8780.19572129»
theorem «CA:8780@RTC8780.19572129» : Checked TaxLaw.StatutoryCases.«CA:8780@RTC8780.19572129» Registered.positions7133 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8780@RTC8780.19572129».rule.agrees⟩

namespace «CA:8781@RTC8781.202449922»
def site := TaxLaw.StatutoryCases.«CA:8781@RTC8781.202449922»
theorem version : site.anchor = { key := "CA:8781@RTC8781.202449922", digest := "2cfc222773acf7715828c4c03220019ba6e3d93059e400702c7aee19dfead3c4" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.deficiency, recipient := TaxLaw.CheckCalifornia.NoticeParty.fuelUser, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [TaxLaw.CheckCalifornia.ServiceComponent.determination], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8781@RTC8781.202449922»
theorem «CA:8781@RTC8781.202449922» : Checked TaxLaw.StatutoryCases.«CA:8781@RTC8781.202449922» Registered.positions7134 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8781@RTC8781.202449922».rule.agrees⟩

namespace «CA:8804@RTC8804.1963556»
def site := TaxLaw.StatutoryCases.«CA:8804@RTC8804.1963556»
theorem version : site.anchor = { key := "CA:8804@RTC8804.1963556", digest := "8ea7bb7bf1a6be49913aa115e4328d946623038b5b1c2c1954041439af30c874" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, party := TaxLaw.CheckCalifornia.OmissionParty.user, requiredReturnOrReport := TaxLaw.CheckCalifornia.FilingStatus.neglectedOrRefused, cause := { negligentOrNeglectful := false, intentionalDisregardOfPartOrAuthorizedRules := false, fraud := true, intentToDefraud := true, intentToEvadeTax := false, otherIntentToEvadePartOrRules := false }, assessedTaxOrFeeCents := 10001, otherNonPenaltyAmountRequiredCents := 0 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { additionalHundredthsOfCent := 250025, cumulativeWithBasePenaltyUnderRTC := 8801 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8804@RTC8804.1963556»
theorem «CA:8804@RTC8804.1963556» : Checked TaxLaw.StatutoryCases.«CA:8804@RTC8804.1963556» Registered.positions7141 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8804@RTC8804.1963556».rule.agrees⟩

namespace «CA:8805@RTC8805.202449926»
def site := TaxLaw.StatutoryCases.«CA:8805@RTC8805.202449926»
theorem version : site.anchor = { key := "CA:8805@RTC8805.202449926", digest := "cce7a908fcd0f97d0b3b3aae427b78ba1d26d3562e0f0eea2dda298742444578" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.nonfilingEstimate, recipient := TaxLaw.CheckCalifornia.NoticeParty.fuelUser, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [TaxLaw.CheckCalifornia.ServiceComponent.estimate, TaxLaw.CheckCalifornia.ServiceComponent.determination], servePromptlyAfterDetermination := true, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8805@RTC8805.202449926»
theorem «CA:8805@RTC8805.202449926» : Checked TaxLaw.StatutoryCases.«CA:8805@RTC8805.202449926» Registered.positions7142 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8805@RTC8805.202449926».rule.agrees⟩

namespace «CA:8829@RTC8829.202449927»
def site := TaxLaw.StatutoryCases.«CA:8829@RTC8829.202449927»
theorem version : site.anchor = { key := "CA:8829@RTC8829.202449927", digest := "58fb4b2712ce6142c64a0380bbbc30729d780c8c5626f1372b94875180bd7fce" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.jeopardyArticle, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := false, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8829@RTC8829.202449927»
theorem «CA:8829@RTC8829.202449927» : Checked TaxLaw.StatutoryCases.«CA:8829@RTC8829.202449927» Registered.positions7147 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8829@RTC8829.202449927».rule.agrees⟩

namespace «CA:8851.5@RTC8851.5.1967881»
def site := TaxLaw.StatutoryCases.«CA:8851.5@RTC8851.5.1967881»
theorem version : site.anchor = { key := "CA:8851.5@RTC8851.5.1967881", digest := "7ad7761c54a31144d4c4bfffbbab2cc509eddac6d382f67aa421b364e59cb153" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, kind := TaxLaw.CheckCalifornia.RequestKind.redetermination, written := true, specificGrounds := true, daysUntilOrderOrDecision := some 1 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { writingAndSpecificGroundsPresent := true, mayAmendToAddGrounds := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8851.5@RTC8851.5.1967881»
theorem «CA:8851.5@RTC8851.5.1967881» : Checked TaxLaw.StatutoryCases.«CA:8851.5@RTC8851.5.1967881» Registered.positions7148 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8851.5@RTC8851.5.1967881».rule.agrees⟩

namespace «CA:8851@RTC8851.1984193115»
def site := TaxLaw.StatutoryCases.«CA:8851@RTC8851.1984193115»
theorem version : site.anchor = { key := "CA:8851@RTC8851.1984193115", digest := "fabe6429347b2a1fded5e3819ea1ed2cd914c2002bea8a4374cdb4efb05a97b8" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.fuelUser, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.PetitionDisposition.rightToPetition 132 false false)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8851@RTC8851.1984193115»
theorem «CA:8851@RTC8851.1984193115» : Checked TaxLaw.StatutoryCases.«CA:8851@RTC8851.1984193115» Registered.positions7149 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8851@RTC8851.1984193115».rule.agrees⟩

namespace «CA:8852@RTC8852.19572129»
def site := TaxLaw.StatutoryCases.«CA:8852@RTC8852.19572129»
theorem version : site.anchor = { key := "CA:8852@RTC8852.19572129", digest := "15b27d21a35756d324ea58647085c496bec58bfb5be4362eb28593cc0572d091" } := rfl
def input : site.rule.Facts := { request := { account := TaxLaw.CheckCalifornia.Account.useFuel, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, role := TaxLaw.CheckCalifornia.NoticeParty.fuelUser, determinedAgainstApplicant := true, directlyInterested := false, challengesDirectorsHazardousWasteClassification := false, effectiveServiceDay := 100, daysClosedFromThirtiethDay := 2 }, noticeIssuedDay := 100, filedDay := 132, oralHearingRequestedInPetition := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mustReconsider := true, grantOralHearingWithTimeAndPlaceNoticeDays := some 10, evidenceAndArgumentBeforeBoardOrRepresentative := false, notifyCommissionerToo := false, expresslyWritten := false, noticeMethodUnderRTC := none, mayContinueIfNecessary := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8852@RTC8852.19572129»
theorem «CA:8852@RTC8852.19572129» : Checked TaxLaw.StatutoryCases.«CA:8852@RTC8852.19572129» Registered.positions7151 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8852@RTC8852.19572129».rule.agrees⟩

namespace «CA:8853@RTC8853.202449928»
def site := TaxLaw.StatutoryCases.«CA:8853@RTC8853.202449928»
theorem version : site.anchor = { key := "CA:8853@RTC8853.202449928", digest := "c726914185d70d0f5eceaf1582ac861a6439ed5e62acc72ed7401a3dd31e2239" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, orderOrDecisionOnRedetermination := true, insuranceDeficiencyAssessment := false, addressedToPetitioner := true, recipient := TaxLaw.CheckCalifornia.NoticeParty.fuelUser, notice := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 100 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { statutoryFinalityDay := 130, thisSectionMakesResultingAssessmentPayableThen := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8853@RTC8853.202449928»
theorem «CA:8853@RTC8853.202449928» : Checked TaxLaw.StatutoryCases.«CA:8853@RTC8853.202449928» Registered.positions7152 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8853@RTC8853.202449928».rule.agrees⟩

namespace «CA:8854@RTC8854.19547»
def site := TaxLaw.StatutoryCases.«CA:8854@RTC8854.19547»
theorem version : site.anchor = { key := "CA:8854@RTC8854.19547", digest := "92c7e8c57f469aee643870954e04d40438b418d90c8ab2e41660b3337d1e263a" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, source := TaxLaw.CheckCalifornia.AssessmentSource.articleOfSameChapter 2, finalDay := 130, consecutiveHolidaysStartingOnFinalDay := 2, principalCents := 50000, paidOrCreditedToPrincipal := [(132, 20000), (133, 30000)], asOfEndOfDay := 140 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { determinationDueInFullOnFinalityDay := 130, lastTimelyPaymentDay := 132, addedPenaltyTenthsOfCent := 30000, remittanceAndCopy := TaxLaw.CheckCalifornia.NoticeRemittance.noAdditionalDirectionHere }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8854@RTC8854.19547»
theorem «CA:8854@RTC8854.19547» : Checked TaxLaw.StatutoryCases.«CA:8854@RTC8854.19547» Registered.positions7153 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8854@RTC8854.19547».rule.agrees⟩

namespace «CA:8855@RTC8855.202449929»
def site := TaxLaw.StatutoryCases.«CA:8855@RTC8855.202449929»
theorem version : site.anchor = { key := "CA:8855@RTC8855.202449929", digest := "863c7b14b6f36063e8d7d4b018080f438d2cc34f764a33e9af4cf80c855abb33" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, proceeding := TaxLaw.CheckCalifornia.NoticeTopic.redeterminationArticle, recipient := TaxLaw.CheckCalifornia.NoticeParty.other, document := { written := true, addressedToPartyAtRecordedAddress := true, attempt := TaxLaw.CheckCalifornia.NoticeAttempt.mail 14 (TaxLaw.CheckCalifornia.MailSite.namedPostFacility) true } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { useOfPrescribedMannerMandatory := true, writtenNoticeContentsUnderThisSection := [], servePromptlyAfterDetermination := false, methodCompleteAt := some 14, extensionForMailOrPortalTransit := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8855@RTC8855.202449929»
theorem «CA:8855@RTC8855.202449929» : Checked TaxLaw.StatutoryCases.«CA:8855@RTC8855.202449929» Registered.positions7154 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8855@RTC8855.202449929».rule.agrees⟩

namespace «CA:8972@RTC8972.19741516»
def site := TaxLaw.StatutoryCases.«CA:8972@RTC8972.19741516»
theorem version : site.anchor = { key := "CA:8972@RTC8972.19741516", digest := "e611fe32e6a5dd487ab226e954853e65840950ab2f55ac009cae42047f89529f" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.collectDelinquency, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.mayAttachUnderCCPTitle6point5Chapter5Without485010Showing)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:8972@RTC8972.19741516»
theorem «CA:8972@RTC8972.19741516» : Checked TaxLaw.StatutoryCases.«CA:8972@RTC8972.19741516» Registered.positions7171 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:8972@RTC8972.19741516».rule.agrees⟩

namespace «CA:9032@RTC9032.199610035»
def site := TaxLaw.StatutoryCases.«CA:9032@RTC9032.199610035»
theorem version : site.anchor = { key := "CA:9032@RTC9032.199610035", digest := "acd2187a24e5d50390980608af09f5366dde40f2c598cc438af452b09117111d" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, debtorIsPartnership := true, writtenAgreement := true, titleToAllBusinessAssetsInPartnershipNameRequired := true, applicantFurnishedToAgencyAt := TaxLaw.CheckCalifornia.FurnishedAt.sellerPermitApplication }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.FirmProtection.preserveCorporations16307cAndD)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:9032@RTC9032.199610035»
theorem «CA:9032@RTC9032.199610035» : Checked TaxLaw.StatutoryCases.«CA:9032@RTC9032.199610035» Registered.positions7194 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:9032@RTC9032.199610035».rule.agrees⟩

namespace «CA:9153@RTC9153.194138»
def site := TaxLaw.StatutoryCases.«CA:9153@RTC9153.194138»
theorem version : site.anchor = { key := "CA:9153@RTC9153.194138", digest := "d8249c99bc05f98015c8a03795407bdb2f694b294264a03dac57a8c183608a9a" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, kind := TaxLaw.CheckCalifornia.RequestKind.taxRefund, inWriting := true, identifiesSpecificGrounds := true, signature := TaxLaw.CheckCalifornia.Signature.claimant, classMembers := [] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ClaimForm.meetsThisSectionsForm)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:9153@RTC9153.194138»
theorem «CA:9153@RTC9153.194138» : Checked TaxLaw.StatutoryCases.«CA:9153@RTC9153.194138» Registered.positions7206 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:9153@RTC9153.194138».rule.agrees⟩

namespace «CA:9156@RTC9156.19984203»
def site := TaxLaw.StatutoryCases.«CA:9156@RTC9156.19984203»
theorem version : site.anchor = { key := "CA:9156@RTC9156.19984203", digest := "23e7a7ff4e5f549be960cad4c76b5a29195d9bf5c555dcfcde52d8694dd0d4a4" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, overpaidCents := 2100, insurerOrSurplusLineBroker := true, agencyFoundIntentional := false, agencyFoundCareless := false, agencyFoundOutsideBonaFideOrderlyDischargeOfReasonablySupposedLiability := false, filedRefundClaim := true, claimantRequestedDeferral := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { allInterestOnOverpaymentForbidden := false, mayConditionDeferralOnWaiverLimitedToRequestedPeriod := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:9156@RTC9156.19984203»
theorem «CA:9156@RTC9156.19984203» : Checked TaxLaw.StatutoryCases.«CA:9156@RTC9156.19984203» Registered.positions7208 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:9156@RTC9156.19984203».rule.agrees⟩

namespace «CA:9171@RTC9171.1941870»
def site := TaxLaw.StatutoryCases.«CA:9171@RTC9171.1941870»
theorem version : site.anchor = { key := "CA:9171@RTC9171.1941870", digest := "d78ef831c6a3e8eb4e35facfcc729a72ac0824204839432029c0c96aae5e1350" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, defendant := TaxLaw.CheckCalifornia.ProcessDefendant.state, conduct := TaxLaw.CheckCalifornia.Restraint.collectTax, agencyDeterminedTax := true, collectingPropertyTaxInBankruptcy := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { thisSectionForbidsIssuingRestraint := true, countyMayRequestReasonableAttorneyFees := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:9171@RTC9171.1941870»
theorem «CA:9171@RTC9171.1941870» : Checked TaxLaw.StatutoryCases.«CA:9171@RTC9171.1941870» Registered.positions7209 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:9171@RTC9171.1941870».rule.agrees⟩

namespace «CA:9175@RTC9175.194138»
def site := TaxLaw.StatutoryCases.«CA:9175@RTC9175.194138»
theorem version : site.anchor = { key := "CA:9175@RTC9175.194138", digest := "cf653758b029ac36946edef14b5a344cee43241e0af36c587c10c6205d448688" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, defendant := TaxLaw.CheckCalifornia.DefendantAuthority.taxAgency, recoveryOfPaidItem := some (TaxLaw.CheckCalifornia.PaidItem.tax), rtcCauseOfAction := 0, payerId := 1, broughtById := 2, inNameOfId := 2, assignments := [{ assigneeId := 2, acquiredUnderlyingBusiness := false, succeededToInterestByAcquisition := false }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { assigneeBar := true, separateOtherPayerBar := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:9175@RTC9175.194138»
theorem «CA:9175@RTC9175.194138» : Checked TaxLaw.StatutoryCases.«CA:9175@RTC9175.194138» Registered.positions7215 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:9175@RTC9175.194138».rule.agrees⟩

namespace «CA:9182@RTC9182.199860920»
def site := TaxLaw.StatutoryCases.«CA:9182@RTC9182.199860920»
theorem version : site.anchor = { key := "CA:9182@RTC9182.199860920", digest := "3ca700a1ad62fb6ac37441927b58084f6b2192a6ecb62015c1443a554b50693b" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCalifornia.CourtEffect.courtMayOrderVenueChange)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:9182@RTC9182.199860920»
theorem «CA:9182@RTC9182.199860920» : Checked TaxLaw.StatutoryCases.«CA:9182@RTC9182.199860920» Registered.positions7217 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:9182@RTC9182.199860920».rule.agrees⟩

namespace «CA:9183@RTC9183.199860921»
def site := TaxLaw.StatutoryCases.«CA:9183@RTC9183.199860921»
theorem version : site.anchor = { key := "CA:9183@RTC9183.199860921", digest := "771d4935b056c2bb6f56a933c2f15ae78231cdd2e051df88d3167af034ecaf37" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, filedInCourtOnBehalfOfCalifornia := true, remedy := TaxLaw.CheckCalifornia.CivilRemedy.recoverErroneousCredit, attorneyGeneralConsentsToVenueChange := true, prosecutorConsentsToVenueChange := true, courtOrderedChange := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.CourtEffect.attorneyGeneralMustProsecuteCivilProcedureApplies)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:9183@RTC9183.199860921»
theorem «CA:9183@RTC9183.199860921» : Checked TaxLaw.StatutoryCases.«CA:9183@RTC9183.199860921» Registered.positions7218 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:9183@RTC9183.199860921».rule.agrees⟩

namespace «CA:9257@RTC9257.1974610»
def site := TaxLaw.StatutoryCases.«CA:9257@RTC9257.1974610»
theorem version : site.anchor = { key := "CA:9257@RTC9257.1974610", digest := "3069b772c84a44c0c30ac5c3b5efb194927fa46c50308a8b6d1a6360e4ad7651" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, noticeRequiredInPart := true, partProvidesForMailOrService := true, specificMethodOtherwiseRequired := false, administrativeOrCourtProceeding := true, certifyingParty := TaxLaw.CheckCalifornia.Officer.agencyEmployee, methodStatedOnCertificate := TaxLaw.CheckCalifornia.Delivery.mail }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { primaFacieProofOfFactAndRegularity := true, mayMailOrServePersonallyLikeDeficiencyNotice := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:9257@RTC9257.1974610»
theorem «CA:9257@RTC9257.1974610» : Checked TaxLaw.StatutoryCases.«CA:9257@RTC9257.1974610» Registered.positions7229 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:9257@RTC9257.1974610».rule.agrees⟩

namespace «CA:9259.1@RTC9259.1.20141057»
def site := TaxLaw.StatutoryCases.«CA:9259.1@RTC9259.1.20141057»
theorem version : site.anchor = { key := "CA:9259.1@RTC9259.1.20141057", digest := "adeeb5c4ed8c44e98b8cdbce3b4282b743a1b6bf4d9e4b6d1e13ebe1cfd3ad95" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, charge := TaxLaw.CheckCalifornia.AuditCharge.taxedUnderPart, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:9259.1@RTC9259.1.20141057»
theorem «CA:9259.1@RTC9259.1.20141057» : Checked TaxLaw.StatutoryCases.«CA:9259.1@RTC9259.1.20141057» Registered.positions7231 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:9259.1@RTC9259.1.20141057».rule.agrees⟩

namespace «CA:9259.2@RTC9259.2.20141058»
def site := TaxLaw.StatutoryCases.«CA:9259.2@RTC9259.2.20141058»
theorem version : site.anchor = { key := "CA:9259.2@RTC9259.2.20141058", digest := "f49af4f3ceac58abf07417cb727dcf9d8525dfe139d0dfc8dddbd35b078f0fb7" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, selectedByAgency := true, additionalCriteriaImposed := false, agencyIdentified := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactions, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionSchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], examinedForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.papers, TaxLaw.CheckCalifornia.AuditMaterial.records, TaxLaw.CheckCalifornia.AuditMaterial.equipment], madeAvailableForVerification := [TaxLaw.CheckCalifornia.AuditMaterial.computations] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { agencyMustIdentify := [TaxLaw.CheckCalifornia.AuditStep.period, TaxLaw.CheckCalifornia.AuditStep.transactions, TaxLaw.CheckCalifornia.AuditStep.liabilityProcedures, TaxLaw.CheckCalifornia.AuditStep.recordsForReview, TaxLaw.CheckCalifornia.AuditStep.transactionSchedule, TaxLaw.CheckCalifornia.AuditStep.completionPeriod, TaxLaw.CheckCalifornia.AuditStep.liabilityAndInterestPaymentPeriod], participantMustReviewForUnreportedLiability := [TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.papers, TaxLaw.CheckCalifornia.AuditMaterial.records, TaxLaw.CheckCalifornia.AuditMaterial.equipment], participantMustMakeAvailable := [TaxLaw.CheckCalifornia.AuditMaterial.computations, TaxLaw.CheckCalifornia.AuditMaterial.books, TaxLaw.CheckCalifornia.AuditMaterial.papers, TaxLaw.CheckCalifornia.AuditMaterial.records, TaxLaw.CheckCalifornia.AuditMaterial.equipment], agencyRequirementsIdentified := true, examinationComplete := true, disclosureComplete := false, sameInformationRequiredInOtherAudits := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:9259.2@RTC9259.2.20141058»
theorem «CA:9259.2@RTC9259.2.20141058» : Checked TaxLaw.StatutoryCases.«CA:9259.2@RTC9259.2.20141058» Registered.positions7232 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:9259.2@RTC9259.2.20141058».rule.agrees⟩

namespace «CA:9259.3@RTC9259.3.20141059»
def site := TaxLaw.StatutoryCases.«CA:9259.3@RTC9259.3.20141059»
theorem version : site.anchor = { key := "CA:9259.3@RTC9259.3.20141059", digest := "0dfbbe4d6fe4b31a15d5d2e418aa3b28f573b206903dcb89424b005ded4c153d" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, assertedPowerUnderRTC := 9254, requested := TaxLaw.CheckCalifornia.AuditMaterial.records }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.ReservedPower.managedAuditDoesNotLimitExamination 9254)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:9259.3@RTC9259.3.20141059»
theorem «CA:9259.3@RTC9259.3.20141059» : Checked TaxLaw.StatutoryCases.«CA:9259.3@RTC9259.3.20141059» Registered.positions7233 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:9259.3@RTC9259.3.20141059».rule.agrees⟩

namespace «CA:9259.4@RTC9259.4.201410510»
def site := TaxLaw.StatutoryCases.«CA:9259.4@RTC9259.4.201410510»
theorem version : site.anchor = { key := "CA:9259.4@RTC9259.4.201410510", digest := "ed48ccf72c1af3074bcdf41c57bd7215519f254957762ac3a9a325b759767ba7" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, beganManagedAudit := true, completed := true, verifiedByAgency := true, agreementVoidedByAgency := false, failedRequirementNumbers := [], periodStart := 1, periodEnd := 90, liabilityDay := 90, unpaidCents := 10000, ordinaryAnnualBasisPoints := 900, instructedPaymentStart := 95, instructedPaymentEnd := 105 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { reducedRateHalfBasisPoints := some 900, mustPayLiabilityAndInterestWithin := some (95, 105), agencyMayResumeExaminationUnderLaw := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:9259.4@RTC9259.4.201410510»
theorem «CA:9259.4@RTC9259.4.201410510» : Checked TaxLaw.StatutoryCases.«CA:9259.4@RTC9259.4.201410510» Registered.positions7234 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:9259.4@RTC9259.4.201410510».rule.agrees⟩

namespace «CA:9259@RTC9259.20141056»
def site := TaxLaw.StatutoryCases.«CA:9259@RTC9259.20141056»
theorem version : site.anchor = { key := "CA:9259@RTC9259.20141056", digest := "fc3f44f9ef8b8e513221c43a1105f2a642d18c78a8b3d730a3413dfe7e5d508a" } := rfl
def input : site.rule.Facts := { account := TaxLaw.CheckCalifornia.Account.useFuel, role := TaxLaw.CheckCalifornia.AuditActor.taxpayer, charge := TaxLaw.CheckCalifornia.AuditCharge.taxedUnderPart, statutoryExemptions := 0, agencyRegardsExemptionsAsFew := false, clearlyDefined := [true], agencyRegardsIssuesAsFew := false, agreedToParticipate := true, resourcesToFollowInstructions := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCalifornia.AuditDecision.agencyDecidesVoluntaryProgram (TaxLaw.CheckCalifornia.EligibilityStandard.efficientAuditingResourcesAndMaximumEffectiveness))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «CA:9259@RTC9259.20141056»
theorem «CA:9259@RTC9259.20141056» : Checked TaxLaw.StatutoryCases.«CA:9259@RTC9259.20141056» Registered.positions7235 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«CA:9259@RTC9259.20141056».rule.agrees⟩

namespace «US:1023»
def site := TaxLaw.StatutoryCases.«US:1023»
theorem version : site.anchor = { key := "US:1023", digest := "088eabdbe73e1c340ea876d30af9a80677d5bec9ede323f69e2100dee4572919" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 301(c)(2)", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:1023»
theorem «US:1023» : Checked TaxLaw.StatutoryCases.«US:1023» Registered.positions7397 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:1023».rule.agrees⟩

namespace «US:1063»
def site := TaxLaw.StatutoryCases.«US:1063»
theorem version : site.anchor = { key := "US:1063", digest := "f3fb546a7a44de23033774c0ffd77875fdf5cf454a82c8e5084c93c4faafa7e6" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 57307 of title 46 ", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:1063»
theorem «US:1063» : Checked TaxLaw.StatutoryCases.«US:1063» Registered.positions7424 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:1063».rule.agrees⟩

namespace «US:11»
def site := TaxLaw.StatutoryCases.«US:11»
theorem version : site.anchor = { key := "US:11", digest := "b1ea53f200e3452b2de68b75a67ade9974b52f56a6aeb9b2fff4719c87d483ef" } := rfl
def input : site.rule.Facts := { organization := TaxLaw.CheckCorporate.Jurisdiction11.domesticCorporation, savings := none, otherStatute := none, foreignConnection := none, taxableIncomeCents := some 10000000, taxableEffectivelyConnectedIncomeCents := none }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCorporate.Assessment11.domestic 210000000)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:11»
theorem «US:11» : Checked TaxLaw.StatutoryCases.«US:11» Registered.positions7430 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:11».rule.agrees⟩

namespace «US:111»
def site := TaxLaw.StatutoryCases.«US:111»
theorem version : site.anchor = { key := "US:111", digest := "855415af1c7e56fcf8cb455a226debbf70dc020fe36b73c3e29a0c0a9edc80b0" } := rfl
def input : site.rule.Facts := { firstDay := { year := 2025, month := 1, day := 1 }, lastPriorDay := { year := 2023, month := 12, day := 31 }, item := TaxLaw.CheckFederalRecovery.Item.recovery { taxes := TaxLaw.CheckFederalRecovery.Pool.ordinaryAnd531And541, deductedCents := 800000, aggregatePreviouslyRecoveredCents := 100000, excludedEarlierCents := 100000, undeductedBasisFirstCents := 20000, receivedCents := 550000, originalAndCarryYears := [TaxLaw.CheckFederalRecovery.Used.bases 1900000 1500000 0 0], unconsumedBalances := [{ withItemCents := 200000, withoutItemCents := 50000, finalDay := some { year := 2025, month := 1, day := 1 } }] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckFederalRecovery.Result.deduction (TaxLaw.CheckFederalRecovery.Pool.ordinaryAnd531And541) 150000 380000 20000)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:111»
theorem «US:111» : Checked TaxLaw.StatutoryCases.«US:111» Registered.positions7432 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:111».rule.agrees⟩

namespace «US:12»
def site := TaxLaw.StatutoryCases.«US:12»
theorem version : site.anchor = { key := "US:12", digest := "b15709763c1dcf357ded2d286963f30c2f6f16f9703ecb39008c627a24ea4531" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 511", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:12»
theorem «US:12» : Checked TaxLaw.StatutoryCases.«US:12» Registered.positions7438 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:12».rule.agrees⟩

namespace «US:1211»
def site := TaxLaw.StatutoryCases.«US:1211»
theorem version : site.anchor = { key := "US:1211", digest := "cbc21a18bc10861dfe257656f519f8c952617cdc37389831357860d1064d2650" } := rfl
def input : site.rule.Facts := { recipient := TaxLaw.CheckFederalCapital.Recipient.individual (TaxCode.Individual.Filing.mfs), entries := [TaxLaw.CheckFederalCapital.Entry.dated { year := 2024, month := 4, day := 3 } { year := 2025, month := 4, day := 3 } 850000 1050000 20000, TaxLaw.CheckFederalCapital.Entry.dated { year := 2024, month := 4, day := 3 } { year := 2025, month := 4, day := 4 } 410000 400000 0] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special { gross := { shortGains := 0, shortLosses := 180000, longGains := 10000, longLosses := 0 }, allowedLoss1211 := 160000, againstOtherIncome := 150000, netShortGain := 0, netShortLoss := 180000, netLongGain := 10000, netLongLoss := 0, capitalGainNetIncome := 0, netCapitalLoss := 20000, netCapitalGain := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:1211»
theorem «US:1211» : Checked TaxLaw.StatutoryCases.«US:1211» Registered.positions7441 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:1211».rule.agrees⟩

namespace «US:1212»
def site := TaxLaw.StatutoryCases.«US:1212»
theorem version : site.anchor = { key := "US:1212", digest := "c7d894bf5368e9723d1913e4d28359602b41d1a105769aac0102ba7522d857e3" } := rfl
def input : site.rule.Facts := TaxLaw.CheckFederalCarry.Books.owner { filingOrEstateTrust := some (TaxCode.Individual.Filing.single), contracts1256 := some { short := -10000, long := -15000 }, otherItems := none, taxableIncomeBeforeFloor := 90000, deduction151OrInLieu := 0, election6781D := true, earlier := { thirdPrior := { gain1256 := 5100, totalGainNet := 2500, roomBeforeNOL := 9000 }, secondPrior := { gain1256 := 8700, totalGainNet := 8700, roomBeforeNOL := 7900 }, previous := { gain1256 := 4500, totalGainNet := 7800, roomBeforeNOL := 6300 } }, mixedContractRemainderFifths := none }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckFederalCarry.Transfers.owner { backDollars := { thirdPrior := 2500, secondPrior := 7900, previous := 4500 }, backFifths := { thirdPrior := { short := 5000, long := 7500 }, secondPrior := { short := 15800, long := 23700 }, previous := { short := 9000, long := 13500 } }, nextFifths := { short := 5200, long := 30300 } } (5200, 30300))
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:1212»
theorem «US:1212» : Checked TaxLaw.StatutoryCases.«US:1212» Registered.positions7442 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:1212».rule.agrees⟩

namespace «US:1222»
def site := TaxLaw.StatutoryCases.«US:1222»
theorem version : site.anchor = { key := "US:1222", digest := "ddbdd5f16621496ea46760a7de60310782df90e35a73e186304a8525051eb1f7" } := rfl
def input : site.rule.Facts := { recipient := TaxLaw.CheckFederalCapital.Recipient.individual (TaxCode.Individual.Filing.mfs), entries := [TaxLaw.CheckFederalCapital.Entry.dated { year := 2024, month := 4, day := 3 } { year := 2025, month := 4, day := 3 } 850000 1050000 20000, TaxLaw.CheckFederalCapital.Entry.dated { year := 2024, month := 4, day := 3 } { year := 2025, month := 4, day := 4 } 410000 400000 0] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special { gross := { shortGains := 0, shortLosses := 180000, longGains := 10000, longLosses := 0 }, allowedLoss1211 := 160000, againstOtherIncome := 150000, netShortGain := 0, netShortLoss := 180000, netLongGain := 10000, netLongLoss := 0, capitalGainNetIncome := 0, netCapitalLoss := 20000, netCapitalGain := 0 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:1222»
theorem «US:1222» : Checked TaxLaw.StatutoryCases.«US:1222» Registered.positions7445 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:1222».rule.agrees⟩

namespace «US:139M»
def site := TaxLaw.StatutoryCases.«US:139M»
theorem version : site.anchor = { key := "US:139M", digest := "bf6c6fc836bc91f2a16bb6fb02b3bb34d60c69faba3cc967c284a6b35f8ba324" } := rfl
def input : site.rule.Facts := { taxYear := 2025, paidToOrForIndividual := true, declaration165iForestOrRangeFire := some { year := 2025, month := 1, day := 8 }, compensatesResultingHarm := true, gross := 30000, otherwiseCompensatedPortion := 0, lostWagesPaidByEmployerPortion := 0 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.outside
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:139M»
theorem «US:139M» : Checked TaxLaw.StatutoryCases.«US:139M» Registered.positions7569 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:139M».rule.agrees⟩

namespace «US:1411»
def site := TaxLaw.StatutoryCases.«US:1411»
theorem version : site.anchor = { key := "US:1411", digest := "7a9f2be6f654dae013964945530cee2089816c3ffd1b1e39330e83c964600d1f" } := rfl
def input : site.rule.Facts := { taxpayer := TaxLaw.CheckFederalInvestment.Subject.individual { filing := TaxLaw.CheckFederalInvestment.IndividualReturn.resident (TaxCode.Individual.Filing.single), agi62 := 35000000, excluded911a1 := 1200000, disallowed911d6 := 300000, cfcPficMAGI := 0, items := { ordinary := { entries := [{ item := TaxLaw.Investment.Item.disposition 4500000 (TaxLaw.Investment.Source.investment), taxed1401b := false }, { item := TaxLaw.Investment.Item.business 2800000 (TaxLaw.Investment.Source.passive469), taxed1401b := true }, { item := TaxLaw.Investment.Item.receipt (TaxLaw.Investment.Portfolio.interest) 150000 (TaxLaw.Investment.Source.workingCapital), taxed1401b := false }, { item := TaxLaw.Investment.Item.distribution (TaxLaw.Investment.Plan.s408) 2000000, taxed1401b := false }], allowedAllocable := 250000 }, activeSales := [{ recognized := 4000000, deemedByActivity := [(TaxLaw.Investment.Source.activeOrdinary, 2900000), (TaxLaw.Investment.Source.passive469, 1400000), (TaxLaw.Investment.Source.investment, -300000)], basisAdjustment1411_10 := 0 }], cfcPficIncomeAdjustment := 0 } }, shortMonthsFromAccountingChange := none }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { adjustedIncomeCents := 35900000, taxableNIICents := 5500000, thresholdTwelfthsOfCent := 240000000, baseTwelfthsOfCent := 66000000, tax12000thsOfCent := 2508000000 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:1411»
theorem «US:1411» : Checked TaxLaw.StatutoryCases.«US:1411» Registered.positions7577 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:1411».rule.agrees⟩

namespace «US:1505»
def site := TaxLaw.StatutoryCases.«US:1505»
theorem version : site.anchor = { key := "US:1505", digest := "170114f10cf99aed9928e53aad99a1de8dc166b496eff5660b6ef389bfd9e041" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 6503(a)(1)", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:1505»
theorem «US:1505» : Checked TaxLaw.StatutoryCases.«US:1505» Registered.positions7606 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:1505».rule.agrees⟩

namespace «US:151»
def site := TaxLaw.StatutoryCases.«US:151»
theorem version : site.anchor = { key := "US:151", digest := "6fc86e46e48a1b47b732d0ef2f368785f2a191ebef8940d6b0f8d5ac5422f3df" } := rfl
def input : site.rule.Facts := TaxLaw.CheckFederalSenior.Facts.individual { household := { firstDay := { year := 2025, month := 1, day := 1 }, lastDay := { year := 2025, month := 12, day := 31 }, spouseDeath := none, unionAtMeasurement := TaxLaw.CheckFederalMarriage.UnionRecord.marriage, separateReturn := false, maintainedAsTaxpayerHome := true, costsPaidByTaxpayerCents := 0, costsPaidByOthersCents := 0, spouseMemberDaysInLastSixMonths := 184, children := [] }, filing := TaxCode.Individual.Filing.mfj, residence := TaxLaw.CheckFederalSenior.Residence.resident, taxpayer := { birthday65 := { year := 2026, month := 1, day := 1 }, numberOnReturn := TaxLaw.CheckFederalSenior.NumberOnReturn.citizenSSNByDeadline, claimableByAnother := false }, taxpayerDeath := none, spouse := some { adult := { birthday65 := { year := 2026, month := 1, day := 1 }, numberOnReturn := TaxLaw.CheckFederalSenior.NumberOnReturn.citizenSSNByDeadline, claimableByAnother := false }, incomeAfterCommunityAllocation := TaxLaw.Definitions.IncomeStatus.hasGross, filedOwnReturn := false }, dependents := [] } { grossCents := 19900000, aboveLineCents := 0, section911AdjustmentCents := 100000, excluded931Cents := 0, excluded933Cents := 0 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { identifiedTaxpayer := true, spouseOnReturn := true, identifiedDependentCount := 0, ordinaryExemptionCents := 0, qualifyingSeniors := 2, enhancedHundredthsOfCent := 60000000 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:151»
theorem «US:151» : Checked TaxLaw.StatutoryCases.«US:151» Registered.positions7607 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:151».rule.agrees⟩

namespace «US:153»
def site := TaxLaw.StatutoryCases.«US:153»
theorem version : site.anchor = { key := "US:153", digest := "d3a2840ba62060ec6d37d4d05504519bbeebc58735f360e5892f95a572379d24" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 642(b)", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:153»
theorem «US:153» : Checked TaxLaw.StatutoryCases.«US:153» Registered.positions7609 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:153».rule.agrees⟩

namespace «US:164»
def site := TaxLaw.StatutoryCases.«US:164»
theorem version : site.anchor = { key := "US:164", digest := "ba789fa3f6c7bc552a32ee9976e784ce588539e91a7d04e347c3ceb8b3782138" } := rfl
def input : site.rule.Facts := TaxLaw.CheckFederalTaxes.Question.deduction { payor := TaxLaw.CheckFederalLevies.Payor.person (TaxCode.Individual.Filing.mfs), agiDollars := 270000, excluded911Cents := 0, excluded931Cents := 0, excluded933Cents := 0, anyForeignTaxCredit901 := true, method := TaxLaw.CheckFederalSalesElection.Method.income, spouseMethod := none, levies := [{ imposedBy := TaxLaw.CheckFederalLevies.Government.stateLocalDC, assessed := TaxLaw.CheckFederalLevies.Assessed.income 2025, paidOrAccruedInYearBeginning := 2025, amountCents := 4200000, inBusinessOr212 := false, acquisitionOrDisposition := none, interestAndMaintenanceOnImprovementCents := none, paidFor := TaxLaw.CheckFederalLevies.PaidFor.own }, { imposedBy := TaxLaw.CheckFederalLevies.Government.foreign, assessed := TaxLaw.CheckFederalLevies.Assessed.income 2025, paidOrAccruedInYearBeginning := 2025, amountCents := 380000, inBusinessOr212 := false, acquisitionOrDisposition := none, interestAndMaintenanceOnImprovementCents := none, paidFor := TaxLaw.CheckFederalLevies.PaidFor.own }, { imposedBy := TaxLaw.CheckFederalLevies.Government.foreign, assessed := TaxLaw.CheckFederalLevies.Assessed.real 0, paidOrAccruedInYearBeginning := 2025, amountCents := 50000, inBusinessOr212 := true, acquisitionOrDisposition := none, interestAndMaintenanceOnImprovementCents := none, paidFor := TaxLaw.CheckFederalLevies.PaidFor.own }], distributions := [], total1401Cents := 200000, additional1401b2Cents := 10000 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckFederalTaxes.Result.deductions { eligibleSalesCents := 0, beforeCapCents := 4200000, capTwentiethsOfCent := some 34000000, afterCapTwentiethsOfCent := 34000000, outsideCapCents := 50000, gstDeemedPaymentDays := [], gstCents := 0, nonemployeeBusiness164fHalfCents := 190000, totalDeductibleTwentiethsOfCent := 36900000, acquisitionCostCents := 0, reductionOfAmountRealizedCents := 0 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:164»
theorem «US:164» : Checked TaxLaw.StatutoryCases.«US:164» Registered.positions7616 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:164».rule.agrees⟩

namespace «US:165»
def site := TaxLaw.StatutoryCases.«US:165»
theorem version : site.anchor = { key := "US:165", digest := "084f61d5b95cdf1b8b96c5b65215443c7439d31277b459e848a4098a2231da0c" } := rfl
def input : site.rule.Facts := TaxLaw.DamageLaw.Question.personal { groupedEvents := [{ identifier := 101, day := { year := 2025, month := 1, day := 8 }, federalAttribution := TaxLaw.Casualty.FederalFinding.stafford401MajorInArea { year := 2025, month := 1, day := 7 }, inPresidentDesignatedArea := true, governorEmergencyInCA := true, electPriorFederal := false, electPriorCA := false, assets := [{ adjustedFedBasis := 90000, adjustedCABasis := 78000, declineInFairMarketValue := 100000, paidOrExpectedCompensation := 20000, coveredPortionLostThroughUntimelyClaim := 0, estateTaxLossClaimed := false }, { adjustedFedBasis := 4000, adjustedCABasis := 4000, declineInFairMarketValue := 3000, paidOrExpectedCompensation := 0, coveredPortionLostThroughUntimelyClaim := 0, estateTaxLossClaimed := false }] }, { identifier := 102, day := { year := 2025, month := 1, day := 8 }, federalAttribution := TaxLaw.Casualty.FederalFinding.notFederal, inPresidentDesignatedArea := false, governorEmergencyInCA := true, electPriorFederal := false, electPriorCA := false, assets := [{ adjustedFedBasis := 58000, adjustedCABasis := 58000, declineInFairMarketValue := 50100, paidOrExpectedCompensation := 30000, coveredPortionLostThroughUntimelyClaim := 0, estateTaxLossClaimed := false }] }], recognizedPersonalInvoluntaryGainsBothIfJoint := 27000, adjustedIncomeBothIfJoint := 100000 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.DamageLaw.Reply.personal { totals := { precedingRawLoss := 0, offsetsOnly := 20000, ordinaryLoss := 0, specialLoss := 72500 }, taxableAsCapital := false, excessGain := 0, lossesAgainstGains := 27000, usableEitherElection := 65500, additionalIfItemizing := 0 })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:165»
theorem «US:165» : Checked TaxLaw.StatutoryCases.«US:165» Registered.positions7617 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:165».rule.agrees⟩

namespace «US:2046»
def site := TaxLaw.StatutoryCases.«US:2046»
theorem version : site.anchor = { key := "US:2046", digest := "53fbd08836adce8ef90e9024213808a11465eb3e20bf844572ee6e724d675cf9" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 2518", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:2046»
theorem «US:2046» : Checked TaxLaw.StatutoryCases.«US:2046» Registered.positions7675 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:2046».rule.agrees⟩

namespace «US:224»
def site := TaxLaw.StatutoryCases.«US:224»
theorem version : site.anchor = { key := "US:224", digest := "78150a6ad6b140eebb8bce30d233e768ff4bca104524ac887aa8a13368ff566f" } := rfl
def input : site.rule.Facts := { persons := { household := { firstDay := { year := 2025, month := 1, day := 1 }, lastDay := { year := 2025, month := 12, day := 31 }, spouseDeath := none, unionAtMeasurement := TaxLaw.CheckFederalMarriage.UnionRecord.marriage, separateReturn := false, maintainedAsTaxpayerHome := true, costsPaidByTaxpayerCents := 0, costsPaidByOthersCents := 0, spouseMemberDaysInLastSixMonths := 184, children := [] }, filing := TaxCode.Individual.Filing.mfj, residence := TaxLaw.CheckFederalSenior.Residence.resident, taxpayer := { birthday65 := { year := 2026, month := 1, day := 1 }, numberOnReturn := TaxLaw.CheckFederalSenior.NumberOnReturn.citizenSSNByDeadline, claimableByAnother := false }, taxpayerDeath := none, spouse := some { adult := { birthday65 := { year := 2026, month := 1, day := 1 }, numberOnReturn := TaxLaw.CheckFederalSenior.NumberOnReturn.citizenSSNByDeadline, claimableByAnother := false }, incomeAfterCommunityAllocation := TaxLaw.Definitions.IncomeStatus.hasGross, filedOwnReturn := false }, dependents := [] }, income := { grossCents := 19900000, aboveLineCents := 0, section911AdjustmentCents := 100000, excluded931Cents := 0, excluded933Cents := 0 }, payroll := { employmentAndTrades := [{ receipts := [{ ttocForActualServices := 101, medium := TaxLaw.ExtraPay.Medium.moneyOrCashSettlement, paidCents := 760000, requiredOrDistributedCents := 10000, payorMayWithholdWithoutConsequence := true, payorDeterminesAmount := true, negotiated := false, tipPool := false, supervisorOrManager := false, service := TaxLaw.CheckFederalTips.Activity.permitted, employerUltimatePayor := false, directHolding := TaxLaw.CheckFederalTips.Owner.unrelated, reclassifiedWagesOrOtherIncome := false, record := TaxLaw.CheckFederalTips.Document.w2Box7 }], nonemployee := none, employerOrOwnBusiness199A := true }], overtime := [{ evidence := TaxLaw.CheckFederalPay.PayRecord.furnishedW2, earnings := TaxLaw.CheckFederalPay.Earnings.simpleWorkweek 46 2400 14400 }] }, spousePayroll := { employmentAndTrades := [], overtime := [{ evidence := TaxLaw.CheckFederalPay.PayRecord.furnishedW2, earnings := TaxLaw.CheckFederalPay.Earnings.statement (TaxLaw.ExtraPay.PayLine.entireTimeAndHalf) 300001 }, { evidence := TaxLaw.CheckFederalPay.PayRecord.furnishedW2, earnings := TaxLaw.CheckFederalPay.Earnings.qualifiedTip }] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { beforeSSTBTransitionTwelfths := 0, allowed2025Twelfths := 9000000, roundedCents := 750000 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:224»
theorem «US:224» : Checked TaxLaw.StatutoryCases.«US:224» Registered.positions7712 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:224».rule.agrees⟩

namespace «US:225»
def site := TaxLaw.StatutoryCases.«US:225»
theorem version : site.anchor = { key := "US:225", digest := "79658e8a45098a76e740c0de91356b1102c2bf1affb687f19ef6ba87595920da" } := rfl
def input : site.rule.Facts := { persons := { household := { firstDay := { year := 2025, month := 1, day := 1 }, lastDay := { year := 2025, month := 12, day := 31 }, spouseDeath := none, unionAtMeasurement := TaxLaw.CheckFederalMarriage.UnionRecord.marriage, separateReturn := false, maintainedAsTaxpayerHome := true, costsPaidByTaxpayerCents := 0, costsPaidByOthersCents := 0, spouseMemberDaysInLastSixMonths := 184, children := [] }, filing := TaxCode.Individual.Filing.mfj, residence := TaxLaw.CheckFederalSenior.Residence.resident, taxpayer := { birthday65 := { year := 2026, month := 1, day := 1 }, numberOnReturn := TaxLaw.CheckFederalSenior.NumberOnReturn.citizenSSNByDeadline, claimableByAnother := false }, taxpayerDeath := none, spouse := some { adult := { birthday65 := { year := 2026, month := 1, day := 1 }, numberOnReturn := TaxLaw.CheckFederalSenior.NumberOnReturn.citizenSSNByDeadline, claimableByAnother := false }, incomeAfterCommunityAllocation := TaxLaw.Definitions.IncomeStatus.hasGross, filedOwnReturn := false }, dependents := [] }, income := { grossCents := 19900000, aboveLineCents := 0, section911AdjustmentCents := 100000, excluded931Cents := 0, excluded933Cents := 0 }, payroll := { employmentAndTrades := [{ receipts := [{ ttocForActualServices := 101, medium := TaxLaw.ExtraPay.Medium.moneyOrCashSettlement, paidCents := 760000, requiredOrDistributedCents := 10000, payorMayWithholdWithoutConsequence := true, payorDeterminesAmount := true, negotiated := false, tipPool := false, supervisorOrManager := false, service := TaxLaw.CheckFederalTips.Activity.permitted, employerUltimatePayor := false, directHolding := TaxLaw.CheckFederalTips.Owner.unrelated, reclassifiedWagesOrOtherIncome := false, record := TaxLaw.CheckFederalTips.Document.w2Box7 }], nonemployee := none, employerOrOwnBusiness199A := true }], overtime := [{ evidence := TaxLaw.CheckFederalPay.PayRecord.furnishedW2, earnings := TaxLaw.CheckFederalPay.Earnings.simpleWorkweek 46 2400 14400 }] }, spousePayroll := { employmentAndTrades := [], overtime := [{ evidence := TaxLaw.CheckFederalPay.PayRecord.furnishedW2, earnings := TaxLaw.CheckFederalPay.Earnings.statement (TaxLaw.ExtraPay.PayLine.entireTimeAndHalf) 300001 }, { evidence := TaxLaw.CheckFederalPay.PayRecord.furnishedW2, earnings := TaxLaw.CheckFederalPay.Earnings.qualifiedTip }] } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { beforeSSTBTransitionTwelfths := 1286404, allowed2025Twelfths := 1286404, roundedCents := 107200 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:225»
theorem «US:225» : Checked TaxLaw.StatutoryCases.«US:225» Registered.positions7713 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:225».rule.agrees⟩

namespace «US:226»
def site := TaxLaw.StatutoryCases.«US:226»
theorem version : site.anchor = { key := "US:226", digest := "fc81c7b39eaa4911eb4e94345d4b7b0542ea345f78872f12687ac56e899e2231" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 691", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:226»
theorem «US:226» : Checked TaxLaw.StatutoryCases.«US:226» Registered.positions7714 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:226».rule.agrees⟩

namespace «US:275»
def site := TaxLaw.StatutoryCases.«US:275»
theorem version : site.anchor = { key := "US:275", digest := "42aabfb57cfa6e683ea72183e4e9f67500f734e1d978e6da5d4aaa6bcbe5ff49" } := rfl
def input : site.rule.Facts := { levy := TaxLaw.CheckFederalTaxBars.Levy.selfEmployment1401 121, assessedCents := 50120 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special { disallowedHalfCents := 50241 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:275»
theorem «US:275» : Checked TaxLaw.StatutoryCases.«US:275» Registered.positions7794 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:275».rule.agrees⟩

namespace «US:3128»
def site := TaxLaw.StatutoryCases.«US:3128»
theorem version : site.anchor = { key := "US:3128", digest := "e3154822e5009a6249b465282fd456e8743b5ed9d392cff67c291039922cb45d" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.permissionToCite
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "Title 26, Chapter 21", designation := "Federal Insurance Contributions Act" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:3128»
theorem «US:3128» : Checked TaxLaw.StatutoryCases.«US:3128» Registered.positions7833 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:3128».rule.agrees⟩

namespace «US:3233»
def site := TaxLaw.StatutoryCases.«US:3233»
theorem version : site.anchor = { key := "US:3233", digest := "0ffda237b125039cfeb15e077d5bd35ea74582fe55ae622ff9c27d28d5737858" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.permissionToCite
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "Title 26, Chapter 22", designation := "Railroad Retirement Tax Act" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:3233»
theorem «US:3233» : Checked TaxLaw.StatutoryCases.«US:3233» Registered.positions7849 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:3233».rule.agrees⟩

namespace «US:3311»
def site := TaxLaw.StatutoryCases.«US:3311»
theorem version : site.anchor = { key := "US:3311", digest := "69f93299e45b9319385dce0568a2b586cedd3d0fc631d457d736394b8d617e19" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.permissionToCite
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "Title 26, Chapter 23", designation := "Federal Unemployment Tax Act" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:3311»
theorem «US:3311» : Checked TaxLaw.StatutoryCases.«US:3311» Registered.positions7863 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:3311».rule.agrees⟩

namespace «US:37»
def site := TaxLaw.StatutoryCases.«US:37»
theorem version : site.anchor = { key := "US:37", digest := "d6f9f7ac3af067f76bc70e04bafc2d900889bbd08e67accc2fa005bc7a29dc8d" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 6401", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:37»
theorem «US:37» : Checked TaxLaw.StatutoryCases.«US:37» Registered.positions7903 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:37».rule.agrees⟩

namespace «US:4084»
def site := TaxLaw.StatutoryCases.«US:4084»
theorem version : site.anchor = { key := "US:4084", digest := "1f309fbad46425adf351caf81f2ed1dc7a6c8c443b3efb7a8fc378b3f2f32dda" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 6420", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:4084»
theorem «US:4084» : Checked TaxLaw.StatutoryCases.«US:4084» Registered.positions7934 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:4084».rule.agrees⟩

namespace «US:4227»
def site := TaxLaw.StatutoryCases.«US:4227»
theorem version : site.anchor = { key := "US:4227", digest := "7a88528b42ddfe1c7e5688c0d0e5e19723ecfb0e1c54afad01b89de04384b1b1" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 7871", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:4227»
theorem «US:4227» : Checked TaxLaw.StatutoryCases.«US:4227» Registered.positions7977 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:4227».rule.agrees⟩

namespace «US:4405»
def site := TaxLaw.StatutoryCases.«US:4405»
theorem version : site.anchor = { key := "US:4405", digest := "68cc7b257e697b0d949e878035888c6fb97e78f7e531e5b00a13be04f7626359" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "sections 4421 to 4423, inclusive; and subtitle F", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:4405»
theorem «US:4405» : Checked TaxLaw.StatutoryCases.«US:4405» Registered.positions8011 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:4405».rule.agrees⟩

namespace «US:4414»
def site := TaxLaw.StatutoryCases.«US:4414»
theorem version : site.anchor = { key := "US:4414", digest := "acfd797bf16e0904b1a5e4b3fd0d316e83245b0a9eb9714f7c5c01b7f979c0d2" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "sections 4421 to 4423, inclusive; and subtitle F", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:4414»
theorem «US:4414» : Checked TaxLaw.StatutoryCases.«US:4414» Registered.positions8016 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:4414».rule.agrees⟩

namespace «US:4484»
def site := TaxLaw.StatutoryCases.«US:4484»
theorem version : site.anchor = { key := "US:4484", digest := "2a071cd400e0097422abe831487d072ca02349510f380fc7733dafde95850153" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "subtitle F", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:4484»
theorem «US:4484» : Checked TaxLaw.StatutoryCases.«US:4484» Registered.positions8035 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:4484».rule.agrees⟩

namespace «US:5»
def site := TaxLaw.StatutoryCases.«US:5»
theorem version : site.anchor = { key := "US:5", digest := "c5c7ee2a445b872f313819087b28116dd88142df27f4dbde0dc7bbbd2fb41aad" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 871", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:5»
theorem «US:5» : Checked TaxLaw.StatutoryCases.«US:5» Registered.positions8164 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:5».rule.agrees⟩

namespace «US:5003»
def site := TaxLaw.StatutoryCases.«US:5003»
theorem version : site.anchor = { key := "US:5003", digest := "a7d6d4cb1ecec86283680a08938c81dd42c5bd8a482695a878eddd5bd3444904" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "sections 5214(a)(2) and 5313", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:5003»
theorem «US:5003» : Checked TaxLaw.StatutoryCases.«US:5003» Registered.positions8173 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:5003».rule.agrees⟩

namespace «US:5045»
def site := TaxLaw.StatutoryCases.«US:5045»
theorem version : site.anchor = { key := "US:5045", digest := "ee0440a3c392088e62792a7a47bbf3ae13286fe55803cb6d57c5aa651eddf5ce" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "subchapter J", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:5045»
theorem «US:5045» : Checked TaxLaw.StatutoryCases.«US:5045» Registered.positions8189 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:5045».rule.agrees⟩

namespace «US:5068»
def site := TaxLaw.StatutoryCases.«US:5068»
theorem version : site.anchor = { key := "US:5068", digest := "784f585781e988ae5b88555e6fdf42146881a0daa85ede13be26800fb3c1944d" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "subtitle F", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:5068»
theorem «US:5068» : Checked TaxLaw.StatutoryCases.«US:5068» Registered.positions8204 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:5068».rule.agrees⟩

namespace «US:5182»
def site := TaxLaw.StatutoryCases.«US:5182»
theorem version : site.anchor = { key := "US:5182", digest := "f65eee12d2f94be54cc1440f32d8efd220cf8c2f07a0acdeee636500a8e0e408" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 5122", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:5182»
theorem «US:5182» : Checked TaxLaw.StatutoryCases.«US:5182» Registered.positions8236 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:5182».rule.agrees⟩

namespace «US:5216»
def site := TaxLaw.StatutoryCases.«US:5216»
theorem version : site.anchor = { key := "US:5216", digest := "73b8bff6471a231b9d5e556511592d776979764362fe3086dd71415d6310030f" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "part I of this subchapter", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:5216»
theorem «US:5216» : Checked TaxLaw.StatutoryCases.«US:5216» Registered.positions8250 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:5216».rule.agrees⟩

namespace «US:5244»
def site := TaxLaw.StatutoryCases.«US:5244»
theorem version : site.anchor = { key := "US:5244", digest := "6224a86136ac6446162153bd3b30ca156a81cd4669b78c424e27398c17ae8ab8" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 5214(a)(1)", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:5244»
theorem «US:5244» : Checked TaxLaw.StatutoryCases.«US:5244» Registered.positions8261 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:5244».rule.agrees⟩

namespace «US:5403»
def site := TaxLaw.StatutoryCases.«US:5403»
theorem version : site.anchor = { key := "US:5403", digest := "b7943d0b771bceff5daa71ae3a533318fe3a02bc22f4114e7f6c5b0d0b2075ad" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 5551", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:5403»
theorem «US:5403» : Checked TaxLaw.StatutoryCases.«US:5403» Registered.positions8320 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:5403».rule.agrees⟩

namespace «US:5512»
def site := TaxLaw.StatutoryCases.«US:5512»
theorem version : site.anchor = { key := "US:5512", digest := "1765b5d7a23e0954f17932048550f1862e22b45b6373b5a8cbc1f531482f41ed" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 5001(a)(6)", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:5512»
theorem «US:5512» : Checked TaxLaw.StatutoryCases.«US:5512» Registered.positions8343 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:5512».rule.agrees⟩

namespace «US:5558»
def site := TaxLaw.StatutoryCases.«US:5558»
theorem version : site.anchor = { key := "US:5558", digest := "ec5971edd2b30e870c30985683648b6f11071f3ae70a298f982e677ae206624f" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 7608", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:5558»
theorem «US:5558» : Checked TaxLaw.StatutoryCases.«US:5558» Registered.positions8351 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:5558».rule.agrees⟩

namespace «US:5663»
def site := TaxLaw.StatutoryCases.«US:5663»
theorem version : site.anchor = { key := "US:5663", digest := "e9684b89ba81e9af41c4d36df3050d9e3f831ae267ca33666b6825117e97c046" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "part IV", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:5663»
theorem «US:5663» : Checked TaxLaw.StatutoryCases.«US:5663» Registered.positions8379 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:5663».rule.agrees⟩

namespace «US:591»
def site := TaxLaw.StatutoryCases.«US:591»
theorem version : site.anchor = { key := "US:591", digest := "1841a6868d58959763b4e179552717c742a09e1b69ae52a886c2b1f653ec0c55" } := rfl
def input : site.rule.Facts := { institution := TaxLaw.CheckCorporate.SavingsKind.otherBank true true true, disjointEntries := [{ purpose := TaxLaw.CheckCorporate.PaymentPurpose.depositInterest, paidOrCreditedToHolder := true, onDemandSubjectOnlyToCustomaryNotice := true, cents := 1200 }, { purpose := TaxLaw.CheckCorporate.PaymentPurpose.depositDividend, paidOrCreditedToHolder := true, onDemandSubjectOnlyToCustomaryNotice := false, cents := 800 }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { mutualForPartII := true, deductibleCents := 1200 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:591»
theorem «US:591» : Checked TaxLaw.StatutoryCases.«US:591» Registered.positions8451 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:591».rule.agrees⟩

namespace «US:594»
def site := TaxLaw.StatutoryCases.«US:594»
theorem version : site.anchor = { key := "US:594", digest := "34a9b810a1f0ce5d8ccfefeeaf8270912a4bcb40d71efca1177ee33637471f3c" } := rfl
def input : site.rule.Facts := { bank := { mutualSavingsBank := true, stockRepresentedByShares := false, stateLawPermitsLifeInsurance := true, separateDepartmentConductsLifeBusiness := true, separateBooks := true, departmentQualifiesUnder816 := true }, nonLifeTaxableCentsExcludingDepartment := some 1400, lifeTaxableCentsOnlyDepartment := some 500 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special { ordinaryHundredthsOfCent := 29400, lifeHundredthsOfCent := 10500, totalHundredthsOfCent := 39900 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:594»
theorem «US:594» : Checked TaxLaw.StatutoryCases.«US:594» Registered.positions8453 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:594».rule.agrees⟩

namespace «US:6117»
def site := TaxLaw.StatutoryCases.«US:6117»
theorem version : site.anchor = { key := "US:6117", digest := "626fc61258ffe764a3387661b88daaada77a16947965c745019ebe443dec634f" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 4102", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:6117»
theorem «US:6117» : Checked TaxLaw.StatutoryCases.«US:6117» Registered.positions8569 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:6117».rule.agrees⟩

namespace «US:6207»
def site := TaxLaw.StatutoryCases.«US:6207»
theorem version : site.anchor = { key := "US:6207", digest := "09c47f34d8bc732d656db956de59f6ae253828945a75da97e71eec45040cc05a" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 7421", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:6207»
theorem «US:6207» : Checked TaxLaw.StatutoryCases.«US:6207» Registered.positions8593 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:6207».rule.agrees⟩

namespace «US:6216»
def site := TaxLaw.StatutoryCases.«US:6216»
theorem version : site.anchor = { key := "US:6216", digest := "ae2a7fff0f291647f4707293a2414e8729433bc5bf14b2865d06f6bcb18de95e" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "subchapter B of chapter 70", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:6216»
theorem «US:6216» : Checked TaxLaw.StatutoryCases.«US:6216» Registered.positions8599 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:6216».rule.agrees⟩

namespace «US:63»
def site := TaxLaw.StatutoryCases.«US:63»
theorem version : site.anchor = { key := "US:63", digest := "0e8828f312f48dfd39eaa46929509655bc1803759ef3b3ad049608e0cc033749" } := rfl
def input : site.rule.Facts := TaxLaw.CheckFederalStandard.Facts.individual { persons := { household := { firstDay := { year := 2025, month := 1, day := 1 }, lastDay := { year := 2025, month := 12, day := 31 }, spouseDeath := none, unionAtMeasurement := TaxLaw.CheckFederalMarriage.UnionRecord.marriage, separateReturn := false, maintainedAsTaxpayerHome := true, costsPaidByTaxpayerCents := 0, costsPaidByOthersCents := 0, spouseMemberDaysInLastSixMonths := 184, children := [] }, filing := TaxCode.Individual.Filing.mfj, residence := TaxLaw.CheckFederalSenior.Residence.resident, taxpayer := { birthday65 := { year := 2026, month := 1, day := 1 }, numberOnReturn := TaxLaw.CheckFederalSenior.NumberOnReturn.citizenSSNByDeadline, claimableByAnother := false }, taxpayerDeath := none, spouse := some { adult := { birthday65 := { year := 2026, month := 1, day := 1 }, numberOnReturn := TaxLaw.CheckFederalSenior.NumberOnReturn.citizenSSNByDeadline, claimableByAnother := false }, incomeAfterCommunityAllocation := TaxLaw.Definitions.IncomeStatus.hasGross, filedOwnReturn := false }, dependents := [] }, income := { grossCents := 19900000, aboveLineCents := 0, section911AdjustmentCents := 100000, excluded931Cents := 0, excluded933Cents := 0 }, earnedIncludingTaxableScholarshipsCents := 12000000, shortDueToAccountingChange443a1 := false, sightAtCloseOrDeath := TaxLaw.Definitions.Sight.doesNotQualify, spouseSightAtCloseOrDeath := TaxLaw.Definitions.Sight.measured { betterEyeWithCorrectionNumerator := 20, denominator := 199, widestFieldTenthsOfDegree := 200 } true false, itemizedOnOriginalReturn := false, spouseItemizedOnSeparateReturn := false, requestedChange := none, deductions := { section199ACents := 0, tips224Cents := 0, overtime225Cents := 0, interest163h4Cents := 0, qualifiedNetDisaster165h6BCents := 400000, remainingItemizedCents := 4200000 } }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckFederalStandard.Result.individual { electionChanged := false, deductsItems := false, standardCents := 3630000, itemsAuthorizedBeforeElectionCents := 4200000, seniorHundredths := 60000000, disasterCents := 400000, signedTaxableHundredths := 1527000000, separateSpouseCheckboxReview := false })
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:63»
theorem «US:63» : Checked TaxLaw.StatutoryCases.«US:63» Registered.positions8612 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:63».rule.agrees⟩

namespace «US:6327»
def site := TaxLaw.StatutoryCases.«US:6327»
theorem version : site.anchor = { key := "US:6327", digest := "14301dbeb4fd8306b862f2feb8cb75741a66dd25b95fa060122bf4c49fd49547" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 5004", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:6327»
theorem «US:6327» : Checked TaxLaw.StatutoryCases.«US:6327» Registered.positions8636 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:6327».rule.agrees⟩

namespace «US:6422»
def site := TaxLaw.StatutoryCases.«US:6422»
theorem version : site.anchor = { key := "US:6422", digest := "73837953fe3453be08540c0c92f2c495a2d2c60b244dfb212e3afa3585c50381" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "subchapter B of chapter 66", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:6422»
theorem «US:6422» : Checked TaxLaw.StatutoryCases.«US:6422» Registered.positions8677 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:6422».rule.agrees⟩

namespace «US:6533»
def site := TaxLaw.StatutoryCases.«US:6533»
theorem version : site.anchor = { key := "US:6533", digest := "f4c12ad6a37e316773dc4987ae18d71442dba3369a2e0bfeded248c2d08b7214" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 2462 of Title 28 of the United States Code", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:6533»
theorem «US:6533» : Checked TaxLaw.StatutoryCases.«US:6533» Registered.positions8709 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:6533».rule.agrees⟩

namespace «US:6612»
def site := TaxLaw.StatutoryCases.«US:6612»
theorem version : site.anchor = { key := "US:6612", digest := "8da592b12504a312777a0cf589137dbbbef3af243493ee705817bbe6aae67dfb" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "28 U.S.C. 2411(a) ", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:6612»
theorem «US:6612» : Checked TaxLaw.StatutoryCases.«US:6612» Registered.positions8716 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:6612».rule.agrees⟩

namespace «US:6864»
def site := TaxLaw.StatutoryCases.«US:6864»
theorem version : site.anchor = { key := "US:6864", digest := "ea470e7f2208417d7d66f0783d3b68e9bc71cffa1266717e20a6e66a728927c3" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 6164(h)", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:6864»
theorem «US:6864» : Checked TaxLaw.StatutoryCases.«US:6864» Registered.positions8825 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:6864».rule.agrees⟩

namespace «US:6904»
def site := TaxLaw.StatutoryCases.«US:6904»
theorem version : site.anchor = { key := "US:6904", digest := "fc15e5c72d4f1f5cd85d6b6de9c19be47ebc93eed834c62d1c4aea69ec726ca6" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 7421(b)", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:6904»
theorem «US:6904» : Checked TaxLaw.StatutoryCases.«US:6904» Registered.positions8833 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:6904».rule.agrees⟩

namespace «US:7012»
def site := TaxLaw.StatutoryCases.«US:7012»
theorem version : site.anchor = { key := "US:7012", digest := "fed3362c53b12407a879cb4f157c7b7a02b4b02c0a66e5f3045d79f1d15ce26c" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "sections 5802, 5841, and 5861", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:7012»
theorem «US:7012» : Checked TaxLaw.StatutoryCases.«US:7012» Registered.positions8840 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:7012».rule.agrees⟩

namespace «US:7103»
def site := TaxLaw.StatutoryCases.«US:7103»
theorem version : site.anchor = { key := "US:7103", digest := "ebd32458103939cfa61b1e283334f80f34b47df399158db035cd30d39f99b7fd" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 6165", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:7103»
theorem «US:7103» : Checked TaxLaw.StatutoryCases.«US:7103» Registered.positions8851 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:7103».rule.agrees⟩

namespace «US:7124»
def site := TaxLaw.StatutoryCases.«US:7124»
theorem version : site.anchor = { key := "US:7124", digest := "08bf016a3a1a0211f836c188d538959bce58e63beec096611d5799954d640f46" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 7206", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:7124»
theorem «US:7124» : Checked TaxLaw.StatutoryCases.«US:7124» Registered.positions8855 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:7124».rule.agrees⟩

namespace «US:7328»
def site := TaxLaw.StatutoryCases.«US:7328»
theorem version : site.anchor = { key := "US:7328", digest := "b57d34c1695ae3dd33f2b4973ce29f8bd8a3f623288cd8d0eae50b06d329fd27" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "28 U. S. C. 2465", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:7328»
theorem «US:7328» : Checked TaxLaw.StatutoryCases.«US:7328» Registered.positions8903 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:7328».rule.agrees⟩

namespace «US:7410»
def site := TaxLaw.StatutoryCases.«US:7410»
theorem version : site.anchor = { key := "US:7410", digest := "34424582a2fbf7282ace6aab1f1dc23a32232b4415383763ff6067ca35666e0b" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "chapter 64", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:7410»
theorem «US:7410» : Checked TaxLaw.StatutoryCases.«US:7410» Registered.positions8925 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:7410».rule.agrees⟩

namespace «US:7437»
def site := TaxLaw.StatutoryCases.«US:7437»
theorem version : site.anchor = { key := "US:7437", digest := "d896102f8fb0233287babd8589d9fb2ed88700b29462a84158261a2e2572c7a7" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 505 of title 11 of the United States Code", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:7437»
theorem «US:7437» : Checked TaxLaw.StatutoryCases.«US:7437» Registered.positions8945 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:7437».rule.agrees⟩

namespace «US:7465»
def site := TaxLaw.StatutoryCases.«US:7465»
theorem version : site.anchor = { key := "US:7465", digest := "4062ad971df6f22971a37ea8a438ae7942f7b65fec6b13454c6c37c1e8d97eb0" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 6902(a)", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:7465»
theorem «US:7465» : Checked TaxLaw.StatutoryCases.«US:7465» Registered.positions8970 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:7465».rule.agrees⟩

namespace «US:7487»
def site := TaxLaw.StatutoryCases.«US:7487»
theorem version : site.anchor = { key := "US:7487", digest := "17539bfa56c26a4ae52303bed8803d7b0b29163ec5b3c14fc94ba6915f180066" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 7463(b)", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:7487»
theorem «US:7487» : Checked TaxLaw.StatutoryCases.«US:7487» Registered.positions8989 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:7487».rule.agrees⟩

namespace «US:7703»
def site := TaxLaw.StatutoryCases.«US:7703»
theorem version : site.anchor = { key := "US:7703", digest := "6915e2177407b4902d5a63234614ef3aaaedbe666b89d280a79c9ed2827a2c4b" } := rfl
def input : site.rule.Facts := { firstDay := { year := 2025, month := 1, day := 1 }, lastDay := { year := 2025, month := 12, day := 31 }, spouseDeath := none, unionAtMeasurement := TaxLaw.CheckFederalMarriage.UnionRecord.marriage, separateReturn := true, maintainedAsTaxpayerHome := true, costsPaidByTaxpayerCents := 10001, costsPaidByOthersCents := 10000, spouseMemberDaysInLastSixMonths := 0, children := [{ relation := TaxLaw.CheckFederalMarriage.Relation.byBirth, dependentClass := TaxLaw.CheckFederalMarriage.Dependency.onlyDisqualifiedBy152e, sharedPrincipalHomeDays := 183, birthOrPlacementInYear := none, deathInYear := none }] }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special { measured := { year := 2025, month := 12, day := 31 }, marriedUnderA := true, marriedWhenBInvoked := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:7703»
theorem «US:7703» : Checked TaxLaw.StatutoryCases.«US:7703» Registered.positions9055 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:7703».rule.agrees⟩

namespace «US:7806»
def site := TaxLaw.StatutoryCases.«US:7806»
theorem version : site.anchor = { key := "US:7806", digest := "2991545b7bb2e95290842e4c620ff2738387d8934f90b734e31390ecd747ab52" } := rfl
def input : site.rule.Facts := TaxLaw.ConstructionLaw.Material.seeWithinTitle
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckConstruction.Weight.referenceOnly)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:7806»
theorem «US:7806» : Checked TaxLaw.StatutoryCases.«US:7806» Registered.positions9064 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:7806».rule.agrees⟩

namespace «US:801»
def site := TaxLaw.StatutoryCases.«US:801»
theorem version : site.anchor = { key := "US:801", digest := "491d71fb32033772b498e15ea487395b5c38071dbbcee3ce45d83777ee53ed1c" } := rfl
def input : site.rule.Facts := { company := { insuranceIssuanceOrReinsuranceBusiness := 8, totalBusinessSameMeasure := 10, issuesQualifyingLifeOrNoncancelableHealth := true, burialCompanyDirectMakerOrFuneralServices := false, initialBook := { lifeReserves816b := 510001, unearnedAndUnpaidNotInLife := 490000, ofThoseNoncancelableOrGuaranteedRenewable := 0, otherRequiredReserves := 10000, qualifiedLoansOutstanding := 10000, noPermanentGuaranteeLife := 0, noPermanentGuaranteeOther := 0 }, closingBook := { lifeReserves816b := 510001, unearnedAndUnpaidNotInLife := 490000, ofThoseNoncancelableOrGuaranteedRenewable := 0, otherRequiredReserves := 10000, qualifiedLoansOutstanding := 10000, noPermanentGuaranteeLife := 0, noPermanentGuaranteeOther := 0 }, insuranceBusinessMeasureAndReserveKindsEstablished := true }, gross803Cents := 1010700, deductions804Cents := 70000, statutoryExemption := none }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { incomeCents := 940700, taxBeforeCreditsHundredthsOfCent := 19754700 }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:801»
theorem «US:801» : Checked TaxLaw.StatutoryCases.«US:801» Registered.positions9084 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:801».rule.agrees⟩

namespace «US:841»
def site := TaxLaw.StatutoryCases.«US:841»
theorem version : site.anchor = { key := "US:841", digest := "0619b2df8594f1c34bfa9bad2b322edbd278e07930a626774908cfffed114674" } := rfl
def input : site.rule.Facts := { tax := TaxLaw.CheckCorporate.InsurerTax.section831, domestic := true, life801bIncome := 0, nonLife832aIncome := 420000 }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary (TaxLaw.CheckCorporate.InsurerCredit.allowForeignOrPossessionCreditAsDomesticCorporationUnder901 420000)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:841»
theorem «US:841» : Checked TaxLaw.StatutoryCases.«US:841» Registered.positions9108 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:841».rule.agrees⟩

namespace «US:843»
def site := TaxLaw.StatutoryCases.«US:843»
theorem version : site.anchor = { key := "US:843", digest := "8fe293fb31f9c781a8def49e3fc16895ae60481cd80d7f9682a5c99848ee9ef6" } := rfl
def input : site.rule.Facts := { insurer := TaxLaw.CheckCorporate.InsurerTax.section801, joinsConsolidated := false, requiredToJoin := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special (TaxLaw.CheckCorporate.InsuranceYear.calendarWithAuthorityUnderRegulationsToAdoptCommonParentYear)
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:843»
theorem «US:843» : Checked TaxLaw.StatutoryCases.«US:843» Registered.positions9110 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:843».rule.agrees⟩

namespace «US:845»
def site := TaxLaw.StatutoryCases.«US:845»
theorem version : site.anchor = { key := "US:845", digest := "b1b767771f2e8ca4b65d1dfe1a2735f44def4df8846558bd91b907348b8ba132" } := rfl
def input : site.rule.Facts := { agreement := true, related482Parties := 1, effectiveAgentOfParty := true, conduitBetweenRelatedPersons := false, secretaryFindsNecessaryForIncomeAmountSourceOrCharacter := true, secretaryFindsSignificantAvoidanceForParty := true }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.special { allocateRelatedItemsRecharacterizeOrOtherwiseAdjustToReflectIncome := true, eliminateAvoidanceIncludingDecember31TerminationJanuary1RestartForParty := true }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:845»
theorem «US:845» : Checked TaxLaw.StatutoryCases.«US:845» Registered.positions9111 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:845».rule.agrees⟩

namespace «US:878»
def site := TaxLaw.StatutoryCases.«US:878»
theorem version : site.anchor = { key := "US:878", digest := "88947942b45728793fbec0cf6288b1430d941a7ddc3ecfcfb7a2f4fa534b79cf" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "sections 512(a) and 4948", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:878»
theorem «US:878» : Checked TaxLaw.StatutoryCases.«US:878» Registered.positions9148 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:878».rule.agrees⟩

namespace «US:885»
def site := TaxLaw.StatutoryCases.«US:885»
theorem version : site.anchor = { key := "US:885", digest := "6c3f65aec17042d2b7ddb451477098d43810a862a04170cb05fd6a45224510bb" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 842", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:885»
theorem «US:885» : Checked TaxLaw.StatutoryCases.«US:885» Registered.positions9155 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:885».rule.agrees⟩

namespace «US:9001»
def site := TaxLaw.StatutoryCases.«US:9001»
theorem version : site.anchor = { key := "US:9001", digest := "f392cf3bee72032ed5084c29c9233a5bdbdf0ec9220f3532ff8bee48fffb9f46" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.permissionToCite
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "Title 26, Chapter 95", designation := "Presidential Election Campaign Fund Act" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:9001»
theorem «US:9001» : Checked TaxLaw.StatutoryCases.«US:9001» Registered.positions9166 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:9001».rule.agrees⟩

namespace «US:9031»
def site := TaxLaw.StatutoryCases.«US:9031»
theorem version : site.anchor = { key := "US:9031", digest := "3100500e2e2919ceab349561f9ab4354ee84f4877ed6f809ce3b48a84c66b4d2" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.permissionToCite
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "Title 26, Chapter 96", designation := "Presidential Primary Matching Payment Account Act" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:9031»
theorem «US:9031» : Checked TaxLaw.StatutoryCases.«US:9031» Registered.positions9180 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:9031».rule.agrees⟩

namespace «US:9500»
def site := TaxLaw.StatutoryCases.«US:9500»
theorem version : site.anchor = { key := "US:9500", digest := "2b27c6ca09dcea2f4a0fbc4ee4a13da7a04c4ea9082fcffc1461732a9b6e4d74" } := rfl
def input : site.rule.Facts := TaxLaw.CheckConstruction.Use.permissionToCite
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { subject := "Title 26, Subtitle I", designation := "Trust Fund Code of 1981" }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:9500»
theorem «US:9500» : Checked TaxLaw.StatutoryCases.«US:9500» Registered.positions9206 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:9500».rule.agrees⟩

namespace «US:9834»
def site := TaxLaw.StatutoryCases.«US:9834»
theorem version : site.anchor = { key := "US:9834", digest := "232744eb4905b3b18d900f9f853a47774e4374746c71614bf6bb3965f0fbff5f" } := rfl
def input : site.rule.Facts := { position := 0, evaluatingTargetItself := false }
def expected : TaxLaw.StatutoryCheck.Outcome site.rule.Effect := TaxLaw.StatutoryCheck.Outcome.ordinary { targetAsPrinted := "section 4980D", independentLegalEffect := false }
theorem checked : site.rule.run input = expected ∧ site.rule.law input expected :=
  site.rule.confirmed input expected (by decide +kernel)

end «US:9834»
theorem «US:9834» : Checked TaxLaw.StatutoryCases.«US:9834» Registered.positions9270 :=
  ⟨rfl, rfl, rfl, by decide +kernel, TaxLaw.StatutoryCases.«US:9834».rule.agrees⟩

private def assessments0 : List Assessment := [
  ⟨TaxLaw.StatutoryCases.«CA:10701@RTC10701.194140», Registered.positions38, «CA:10701@RTC10701.194140»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:11201@RTC11201.19781209», Registered.positions151, «CA:11201@RTC11201.19781209»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:11472@RTC11472.19986958», Registered.positions212, «CA:11472@RTC11472.19986958»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:11473@RTC11473.19986959», Registered.positions213, «CA:11473@RTC11473.19986959»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:11554@RTC11554.194141», Registered.positions246, «CA:11554@RTC11554.194141»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:11571@RTC11571.194141», Registered.positions250, «CA:11571@RTC11571.194141»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:11575@RTC11575.194141», Registered.positions255, «CA:11575@RTC11575.194141»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:11577@RTC11577.1945501», Registered.positions257, «CA:11577@RTC11577.1945501»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:11901@RTC11901.196817», Registered.positions278, «CA:11901@RTC11901.196817»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:12428@RTC12428.20133367», Registered.positions381, «CA:12428@RTC12428.20133367»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:12429@RTC12429.20133370», Registered.positions382, «CA:12429@RTC12429.20133370»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:12431@RTC12431.20133373», Registered.positions384, «CA:12431@RTC12431.20133373»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:12434@RTC12434.20133379», Registered.positions387, «CA:12434@RTC12434.20133379»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:12633@RTC12633.1961740», Registered.positions407, «CA:12633@RTC12633.1961740»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:12634@RTC12634.1961740», Registered.positions408, «CA:12634@RTC12634.1961740»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:12635@RTC12635.1961740», Registered.positions409, «CA:12635@RTC12635.1961740»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:12677@RTC12677.1941113», Registered.positions414, «CA:12677@RTC12677.1941113»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:12678@RTC12678.1941113», Registered.positions415, «CA:12678@RTC12678.1941113»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:12680@RTC12680.19741516», Registered.positions417, «CA:12680@RTC12680.19741516»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:12979@RTC12979.1961740», Registered.positions433, «CA:12979@RTC12979.1961740»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:12984@RTC12984.201333127», Registered.positions440, «CA:12984@RTC12984.201333127»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:13101@RTC13101.1961740», Registered.positions444, «CA:13101@RTC13101.1961740»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:13106@RTC13106.1961740», Registered.positions449, «CA:13106@RTC13106.1961740»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:13108@RTC13108.201333130», Registered.positions451, «CA:13108@RTC13108.201333130»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:13201@RTC13201.199311423», Registered.positions456, «CA:13201@RTC13201.199311423»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:13810.3@RTC13810.3.1982153515», Registered.positions529, «CA:13810.3@RTC13810.3.1982153515»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:13820.12@RTC13820.12.1982153515», Registered.positions534, «CA:13820.12@RTC13820.12.1982153515»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:16700@RTC16700.19771079», Registered.positions670, «CA:16700@RTC16700.19771079»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17001@RTC17001.1955939», Registered.positions721, «CA:17001@RTC17001.1955939»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17016@RTC17016.1955939», Registered.positions737, «CA:17016@RTC17016.1955939»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17024.5@RTC17024.5.20262361», Registered.positions760, «CA:17024.5@RTC17024.5.20262361»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17034@RTC17034.19938777.1», Registered.positions770, «CA:17034@RTC17034.19938777.1»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17043@RTC17043.200412», Registered.positions785, «CA:17043@RTC17043.200412»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17062.3@RTC17062.3.20252319», Registered.positions833, «CA:17062.3@RTC17062.3.20252319»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17062.5@RTC17062.5.199832215», Registered.positions834, «CA:17062.5@RTC17062.5.199832215»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17083@RTC17083.199998714», Registered.positions848, «CA:17083@RTC17083.199998714»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17131.5@RTC17131.5.20056917.6», Registered.positions878, «CA:17131.5@RTC17131.5.20056917.6»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17138.5@RTC17138.5.20227492», Registered.positions903, «CA:17138.5@RTC17138.5.20227492»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17138.6@RTC17138.6.20228412», Registered.positions904, «CA:17138.6@RTC17138.6.20228412»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17138.7@RTC17138.7.20251121», Registered.positions905, «CA:17138.7@RTC17138.7.20251121»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17138.8@RTC17138.8.20262611», Registered.positions906, «CA:17138.8@RTC17138.8.20262611»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17139.2@RTC17139.2.2023555», Registered.positions908, «CA:17139.2@RTC17139.2.2023555»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17139.3@RTC17139.3.2023556», Registered.positions909, «CA:17139.3@RTC17139.3.2023556»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17139.6@RTC17139.6.200569112», Registered.positions911, «CA:17139.6@RTC17139.6.200569112»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17149.1@RTC17149.1.202523122», Registered.positions928, «CA:17149.1@RTC17149.1.202523122»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17149.2@RTC17149.2.202523123», Registered.positions929, «CA:17149.2@RTC17149.2.202523123»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17156.1@RTC17156.1.20262368», Registered.positions939, «CA:17156.1@RTC17156.1.20262368»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17158.5@RTC17158.5.202523126», Registered.positions949, «CA:17158.5@RTC17158.5.202523126»⟩]

private def assessments1 : List Assessment := [
  ⟨TaxLaw.StatutoryCases.«CA:17201.4@RTC17201.4.200569119», Registered.positions961, «CA:17201.4@RTC17201.4.200569119»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17201.5@RTC17201.5.200569120», Registered.positions962, «CA:17201.5@RTC17201.5.200569120»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17201.6@RTC17201.6.202523129», Registered.positions963, «CA:17201.6@RTC17201.6.202523129»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17204.2@RTC17204.2.202523131», Registered.positions968, «CA:17204.2@RTC17204.2.202523131»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17204@RTC17204.202523130», Registered.positions969, «CA:17204@RTC17204.202523130»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17215.1@RTC17215.1.200569126.5», Registered.positions985, «CA:17215.1@RTC17215.1.200569126.5»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17215.4@RTC17215.4.200569126.6», Registered.positions986, «CA:17215.4@RTC17215.4.200569126.6»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17250.2@RTC17250.2.202523138», Registered.positions998, «CA:17250.2@RTC17250.2.202523138»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17256@RTC17256.200569132», Registered.positions1002, «CA:17256@RTC17256.200569132»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17257.2@RTC17257.2.20101423», Registered.positions1003, «CA:17257.2@RTC17257.2.20101423»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17257.4@RTC17257.4.20101424», Registered.positions1004, «CA:17257.4@RTC17257.4.20101424»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17257@RTC17257.20101422», Registered.positions1005, «CA:17257@RTC17257.20101422»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17275.2@RTC17275.2.20101425», Registered.positions1012, «CA:17275.2@RTC17275.2.20101425»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17279.6@RTC17279.6.20101429», Registered.positions1029, «CA:17279.6@RTC17279.6.20101429»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17322.5@RTC17322.5.202523147», Registered.positions1047, «CA:17322.5@RTC17322.5.202523147»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17324@RTC17324.202523149», Registered.positions1050, «CA:17324@RTC17324.202523149»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17553@RTC17553.199998740», Registered.positions1081, «CA:17553@RTC17553.199998740»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17732@RTC17732.199998746», Registered.positions1112, «CA:17732@RTC17732.199998746»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17734.6@RTC17734.6.200569137.6», Registered.positions1114, «CA:17734.6@RTC17734.6.200569137.6»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17760@RTC17760.200569138», Registered.positions1127, «CA:17760@RTC17760.200569138»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17856@RTC17856.200318514», Registered.positions1135, «CA:17856@RTC17856.200318514»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:17857@RTC17857.199998750», Registered.positions1136, «CA:17857@RTC17857.199998750»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:18038.4@RTC18038.4.199832240», Registered.positions1175, «CA:18038.4@RTC18038.4.199832240»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:18038@RTC18038.200318520», Registered.positions1176, «CA:18038@RTC18038.200318520»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:18045@RTC18045.202523161», Registered.positions1180, «CA:18045@RTC18045.202523161»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:18152@RTC18152.201892197», Registered.positions1184, «CA:18152@RTC18152.201892197»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:18415@RTC18415.20008624», Registered.positions1218, «CA:18415@RTC18415.20008624»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:19034@RTC19034.199993110», Registered.positions1414, «CA:19034@RTC19034.199993110»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:19035@RTC19035.201650108», Registered.positions1415, «CA:19035@RTC19035.201650108»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:19036@RTC19036.19933126», Registered.positions1416, «CA:19036@RTC19036.19933126»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:19043@RTC19043.20011912», Registered.positions1421, «CA:19043@RTC19043.20011912»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:19322@RTC19322.19933126», Registered.positions1602, «CA:19322@RTC19322.19933126»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:19372@RTC19372.19933126», Registered.positions1632, «CA:19372@RTC19372.19933126»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:19373@RTC19373.19933126», Registered.positions1633, «CA:19373@RTC19373.19933126»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:19392@RTC19392.199760537», Registered.positions1649, «CA:19392@RTC19392.199760537»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:19412@RTC19412.19933126», Registered.positions1660, «CA:19412@RTC19412.19933126»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:19413@RTC19413.19933126», Registered.positions1661, «CA:19413@RTC19413.19933126»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:19850@RTC19850.20076061», Registered.positions1930, «CA:19850@RTC19850.20076061»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:1@RTC1.1939154», Registered.positions1947, «CA:1@RTC1.1939154»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:20501@RTC20501.197843», Registered.positions1970, «CA:20501@RTC20501.197843»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:20581@RTC20581.198415782», Registered.positions1999, «CA:20581@RTC20581.198415782»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:20625@RTC20625.197843», Registered.positions2014, «CA:20625@RTC20625.197843»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:20639@RTC20639.201889615», Registered.positions2039, «CA:20639@RTC20639.201889615»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:20640@RTC20640.1978576», Registered.positions2052, «CA:20640@RTC20640.1978576»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:20800@RTC20800.20113693», Registered.positions2069, «CA:20800@RTC20800.20113693»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:21001@RTC21001.198815732», Registered.positions2096, «CA:21001@RTC21001.198815732»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23001@RTC23001.200154322», Registered.positions2318, «CA:23001@RTC23001.200154322»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23049.1@RTC23049.1.199111743», Registered.positions2356, «CA:23049.1@RTC23049.1.199111743»⟩]

private def assessments2 : List Assessment := [
  ⟨TaxLaw.StatutoryCases.«CA:23049.2@RTC23049.2.199111744», Registered.positions2357, «CA:23049.2@RTC23049.2.199111744»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23051.5@RTC23051.5.202623633», Registered.positions2360, «CA:23051.5@RTC23051.5.202623633»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23058@RTC23058.200086244», Registered.positions2369, «CA:23058@RTC23058.200086244»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23101.5@RTC23101.5.199387737.5», Registered.positions2378, «CA:23101.5@RTC23101.5.199387737.5»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23101@RTC23101.20123», Registered.positions2379, «CA:23101@RTC23101.20123»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23102@RTC23102.195172», Registered.positions2380, «CA:23102@RTC23102.195172»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23104@RTC23104.200086245», Registered.positions2381, «CA:23104@RTC23104.200086245»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23113@RTC23113.1949557», Registered.positions2382, «CA:23113@RTC23113.1949557»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23114@RTC23114.20034557», Registered.positions2383, «CA:23114@RTC23114.20034557»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23151.1@RTC23151.1.200086248», Registered.positions2384, «CA:23151.1@RTC23151.1.200086248»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23151.2@RTC23151.2.200086249», Registered.positions2385, «CA:23151.2@RTC23151.2.200086249»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23151@RTC23151.2015303484», Registered.positions2386, «CA:23151@RTC23151.2015303484»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23153@RTC23153.20194212», Registered.positions2387, «CA:23153@RTC23153.20194212»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23154@RTC23154.199549817», Registered.positions2388, «CA:23154@RTC23154.199549817»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23155@RTC23155.1977552», Registered.positions2389, «CA:23155@RTC23155.1977552»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23181@RTC23181.200086251», Registered.positions2391, «CA:23181@RTC23181.200086251»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23182@RTC23182.200154327», Registered.positions2392, «CA:23182@RTC23182.200154327»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23183.1@RTC23183.1.200086253», Registered.positions2393, «CA:23183.1@RTC23183.1.200086253»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23183.2@RTC23183.2.200086254», Registered.positions2394, «CA:23183.2@RTC23183.2.200086254»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23183@RTC23183.200086252», Registered.positions2395, «CA:23183@RTC23183.200086252»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23186@RTC23186.200086255», Registered.positions2396, «CA:23186@RTC23186.200086255»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23187@RTC23187.1949557», Registered.positions2397, «CA:23187@RTC23187.1949557»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23188@RTC23188.20004153», Registered.positions2398, «CA:23188@RTC23188.20004153»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23224.5@RTC23224.5.1977552», Registered.positions2408, «CA:23224.5@RTC23224.5.1977552»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23331@RTC23331.2022617131», Registered.positions2438, «CA:23331@RTC23331.2022617131»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23455.5@RTC23455.5.199832264», Registered.positions2450, «CA:23455.5@RTC23455.5.199832264»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23456.5@RTC23456.5.202523182», Registered.positions2452, «CA:23456.5@RTC23456.5.202523182»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23501@RTC23501.199760573», Registered.positions2457, «CA:23501@RTC23501.199760573»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23503@RTC23503.1949557», Registered.positions2458, «CA:23503@RTC23503.1949557»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:23504@RTC23504.19711304», Registered.positions2459, «CA:23504@RTC23504.19711304»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:24308.10@RTC24308.10.20262612», Registered.positions2587, «CA:24308.10@RTC24308.10.20262612»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:24309.1@RTC24309.1.20228413», Registered.positions2599, «CA:24309.1@RTC24309.1.20228413»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:24309.2@RTC24309.2.20251122», Registered.positions2600, «CA:24309.2@RTC24309.2.20251122»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:24309.3@RTC24309.3.20227493», Registered.positions2601, «CA:24309.3@RTC24309.3.20227493»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:24309.6@RTC24309.6.20235513», Registered.positions2603, «CA:24309.6@RTC24309.6.20235513»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:24309.7@RTC24309.7.20235514», Registered.positions2604, «CA:24309.7@RTC24309.7.20235514»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:24327@RTC24327.199695248», Registered.positions2620, «CA:24327@RTC24327.199695248»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:24343.7@RTC24343.7.20023548», Registered.positions2627, «CA:24343.7@RTC24343.7.20023548»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:24355.5@RTC24355.5.202623635», Registered.positions2663, «CA:24355.5@RTC24355.5.202623635»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:24373@RTC24373.19891352111», Registered.positions2694, «CA:24373@RTC24373.19891352111»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:24428@RTC24428.2025231100», Registered.positions2730, «CA:24428@RTC24428.2025231100»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:24456@RTC24456.199111782», Registered.positions2755, «CA:24456@RTC24456.199111782»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:24457@RTC24457.2025231104», Registered.positions2756, «CA:24457@RTC24457.2025231104»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:24471.5@RTC24471.5.2025231108», Registered.positions2761, «CA:24471.5@RTC24471.5.2025231108»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:24661.6@RTC24661.6.2025231112», Registered.positions2785, «CA:24661.6@RTC24661.6.2025231112»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:24691@RTC24691.19881178», Registered.positions2807, «CA:24691@RTC24691.19881178»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:24873@RTC24873.199269826», Registered.positions2824, «CA:24873@RTC24873.199269826»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:24954.1@RTC24954.1.1998322101», Registered.positions2861, «CA:24954.1@RTC24954.1.1998322101»⟩]

private def assessments3 : List Assessment := [
  ⟨TaxLaw.StatutoryCases.«CA:25139@RTC25139.19662», Registered.positions2943, «CA:25139@RTC25139.19662»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:2605@RTC2605.19975464», Registered.positions2988, «CA:2605@RTC2605.19975464»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:2606@RTC2606.19975465», Registered.positions2989, «CA:2606@RTC2606.19975465»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:2610.5@RTC2610.5.199994123», Registered.positions2995, «CA:2610.5@RTC2610.5.199994123»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:2617@RTC2617.19915329», Registered.positions3016, «CA:2617@RTC2617.19915329»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:2618@RTC2618.199153210», Registered.positions3017, «CA:2618@RTC2618.199153210»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:2619@RTC2619.199470520», Registered.positions3018, «CA:2619@RTC2619.199470520»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:2700.1@RTC2700.1.19611926», Registered.positions3036, «CA:2700.1@RTC2700.1.19611926»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:2700@RTC2700.2006538611», Registered.positions3037, «CA:2700@RTC2700.2006538611»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:2701@RTC2701.1949246», Registered.positions3038, «CA:2701@RTC2701.1949246»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:2702@RTC2702.1955384», Registered.positions3039, «CA:2702@RTC2702.1955384»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:2704@RTC2704.199153212», Registered.positions3041, «CA:2704@RTC2704.199153212»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:2705.5@RTC2705.5.199470521», Registered.positions3042, «CA:2705.5@RTC2705.5.199470521»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:2705@RTC2705.199153213», Registered.positions3043, «CA:2705@RTC2705.199153213»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30001@RTC30001.19896341», Registered.positions3141, «CA:30001@RTC30001.19896341»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30191@RTC30191.200092316», Registered.positions3261, «CA:30191@RTC30191.200092316»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30204@RTC30204.19591040», Registered.positions3267, «CA:30204@RTC30204.19591040»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30205@RTC30205.19591040», Registered.positions3268, «CA:30205@RTC30205.19591040»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30206@RTC30206.202449934», Registered.positions3269, «CA:30206@RTC30206.202449934»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30224@RTC30224.19591040», Registered.positions3282, «CA:30224@RTC30224.19591040»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30225@RTC30225.202449938», Registered.positions3283, «CA:30225@RTC30225.202449938»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30244@RTC30244.202449940», Registered.positions3288, «CA:30244@RTC30244.202449940»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30261.5@RTC30261.5.1967881», Registered.positions3289, «CA:30261.5@RTC30261.5.1967881»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30261@RTC30261.1982454169», Registered.positions3290, «CA:30261@RTC30261.1982454169»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30262@RTC30262.19591040», Registered.positions3291, «CA:30262@RTC30262.19591040»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30263@RTC30263.202449941», Registered.positions3292, «CA:30263@RTC30263.202449941»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30264@RTC30264.19591040», Registered.positions3293, «CA:30264@RTC30264.19591040»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30265@RTC30265.202449942», Registered.positions3294, «CA:30265@RTC30265.202449942»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30302@RTC30302.19741516», Registered.positions3304, «CA:30302@RTC30302.19741516»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30353@RTC30353.199610037», Registered.positions3319, «CA:30353@RTC30353.199610037»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30363@RTC30363.19591040», Registered.positions3333, «CA:30363@RTC30363.19591040»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30367@RTC30367.19984206», Registered.positions3337, «CA:30367@RTC30367.19984206»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30382@RTC30382.199860925», Registered.positions3339, «CA:30382@RTC30382.199860925»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30383@RTC30383.199860926», Registered.positions3340, «CA:30383@RTC30383.199860926»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30401@RTC30401.19591040», Registered.positions3342, «CA:30401@RTC30401.19591040»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30407@RTC30407.19591040», Registered.positions3348, «CA:30407@RTC30407.19591040»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30456@RTC30456.1974610», Registered.positions3373, «CA:30456@RTC30456.1974610»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30457.1@RTC30457.1.201410512», Registered.positions3374, «CA:30457.1@RTC30457.1.201410512»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30457.2@RTC30457.2.201410513», Registered.positions3375, «CA:30457.2@RTC30457.2.201410513»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30457.3@RTC30457.3.201410514», Registered.positions3376, «CA:30457.3@RTC30457.3.201410514»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30457.4@RTC30457.4.201410515», Registered.positions3377, «CA:30457.4@RTC30457.4.201410515»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:30457@RTC30457.201410511», Registered.positions3378, «CA:30457@RTC30457.201410511»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:31201@RTC31201.20175052», Registered.positions3437, «CA:31201@RTC31201.20175052»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:32001@RTC32001.19551842», Registered.positions3441, «CA:32001@RTC32001.19551842»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:32261@RTC32261.200092325», Registered.positions3503, «CA:32261@RTC32261.200092325»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:32301.5@RTC32301.5.1967881», Registered.positions3512, «CA:32301.5@RTC32301.5.1967881»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:32301@RTC32301.1982454174», Registered.positions3513, «CA:32301@RTC32301.1982454174»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:32302@RTC32302.1967881», Registered.positions3514, «CA:32302@RTC32302.1967881»⟩]

private def assessments4 : List Assessment := [
  ⟨TaxLaw.StatutoryCases.«CA:32304@RTC32304.1967881», Registered.positions3516, «CA:32304@RTC32304.1967881»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:32305@RTC32305.1967881», Registered.positions3517, «CA:32305@RTC32305.1967881»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:32388@RTC32388.199610038», Registered.positions3544, «CA:32388@RTC32388.199610038»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:32406@RTC32406.19984207», Registered.positions3557, «CA:32406@RTC32406.19984207»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:32411@RTC32411.19551842», Registered.positions3559, «CA:32411@RTC32411.19551842»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:32416@RTC32416.19551842», Registered.positions3564, «CA:32416@RTC32416.19551842»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:32418@RTC32418.19551842», Registered.positions3566, «CA:32418@RTC32418.19551842»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:32432@RTC32432.199860929», Registered.positions3569, «CA:32432@RTC32432.199860929»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:32433@RTC32433.199860930», Registered.positions3570, «CA:32433@RTC32433.199860930»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:32456@RTC32456.1974610», Registered.positions3579, «CA:32456@RTC32456.1974610»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:32458.1@RTC32458.1.201410517», Registered.positions3583, «CA:32458.1@RTC32458.1.201410517»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:32458.2@RTC32458.2.201410518», Registered.positions3584, «CA:32458.2@RTC32458.2.201410518»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:32458.3@RTC32458.3.201410519», Registered.positions3585, «CA:32458.3@RTC32458.3.201410519»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:32458.4@RTC32458.4.201410520», Registered.positions3586, «CA:32458.4@RTC32458.4.201410520»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:32458@RTC32458.201410516», Registered.positions3587, «CA:32458@RTC32458.201410516»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38101@RTC38101.1976176», Registered.positions3813, «CA:38101@RTC38101.1976176»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38414@RTC38414.1976176», Registered.positions3841, «CA:38414@RTC38414.1976176»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38415@RTC38415.1976176», Registered.positions3842, «CA:38415@RTC38415.1976176»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38416@RTC38416.202449955», Registered.positions3843, «CA:38416@RTC38416.202449955»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38424@RTC38424.1976176», Registered.positions3851, «CA:38424@RTC38424.1976176»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38425@RTC38425.202449959», Registered.positions3852, «CA:38425@RTC38425.202449959»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38434@RTC38434.202449960», Registered.positions3856, «CA:38434@RTC38434.202449960»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38441@RTC38441.1976176», Registered.positions3858, «CA:38441@RTC38441.1976176»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38442@RTC38442.1976176», Registered.positions3859, «CA:38442@RTC38442.1976176»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38443@RTC38443.1976176», Registered.positions3860, «CA:38443@RTC38443.1976176»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38445@RTC38445.1976176», Registered.positions3862, «CA:38445@RTC38445.1976176»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38446@RTC38446.1976176», Registered.positions3863, «CA:38446@RTC38446.1976176»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38447@RTC38447.202449961», Registered.positions3864, «CA:38447@RTC38447.202449961»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38512@RTC38512.1976176», Registered.positions3880, «CA:38512@RTC38512.1976176»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38513@RTC38513.1976176», Registered.positions3881, «CA:38513@RTC38513.1976176»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38576@RTC38576.199610039», Registered.positions3908, «CA:38576@RTC38576.199610039»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38603@RTC38603.1976176», Registered.positions3914, «CA:38603@RTC38603.1976176»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38607@RTC38607.1976176», Registered.positions3918, «CA:38607@RTC38607.1976176»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38611@RTC38611.1976176», Registered.positions3919, «CA:38611@RTC38611.1976176»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38615@RTC38615.1976176», Registered.positions3923, «CA:38615@RTC38615.1976176»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38617@RTC38617.1976176», Registered.positions3925, «CA:38617@RTC38617.1976176»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38622@RTC38622.1976176», Registered.positions3927, «CA:38622@RTC38622.1976176»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:38623@RTC38623.1976176», Registered.positions3928, «CA:38623@RTC38623.1976176»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40001@RTC40001.1974991», Registered.positions3975, «CA:40001@RTC40001.1974991»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40068@RTC40068.200092329», Registered.positions4013, «CA:40068@RTC40068.200092329»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40074@RTC40074.1974991», Registered.positions4019, «CA:40074@RTC40074.1974991»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40075@RTC40075.1974991», Registered.positions4020, «CA:40075@RTC40075.1974991»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40076@RTC40076.202449965», Registered.positions4021, «CA:40076@RTC40076.202449965»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40084@RTC40084.1974991», Registered.positions4028, «CA:40084@RTC40084.1974991»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40085@RTC40085.202449969», Registered.positions4029, «CA:40085@RTC40085.202449969»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40091@RTC40091.1974991», Registered.positions4030, «CA:40091@RTC40091.1974991»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40092@RTC40092.1974991», Registered.positions4031, «CA:40092@RTC40092.1974991»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40093@RTC40093.1974991», Registered.positions4032, «CA:40093@RTC40093.1974991»⟩]

private def assessments5 : List Assessment := [
  ⟨TaxLaw.StatutoryCases.«CA:40095@RTC40095.1974991», Registered.positions4034, «CA:40095@RTC40095.1974991»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40096@RTC40096.1993589163», Registered.positions4035, «CA:40096@RTC40096.1993589163»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40097@RTC40097.202449970», Registered.positions4036, «CA:40097@RTC40097.202449970»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40113@RTC40113.1974991», Registered.positions4061, «CA:40113@RTC40113.1974991»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40117@RTC40117.19984208», Registered.positions4065, «CA:40117@RTC40117.19984208»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40125@RTC40125.1974991», Registered.positions4067, «CA:40125@RTC40125.1974991»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40129@RTC40129.1974991», Registered.positions4071, «CA:40129@RTC40129.1974991»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40131@RTC40131.1974991», Registered.positions4073, «CA:40131@RTC40131.1974991»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40136@RTC40136.199860931», Registered.positions4075, «CA:40136@RTC40136.199860931»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40137@RTC40137.199860931», Registered.positions4076, «CA:40137@RTC40137.199860931»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40142@RTC40142.1974991», Registered.positions4078, «CA:40142@RTC40142.1974991»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40143@RTC40143.1974991», Registered.positions4079, «CA:40143@RTC40143.1974991»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40166@RTC40166.1996100310», Registered.positions4093, «CA:40166@RTC40166.1996100310»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40177.1@RTC40177.1.201410522», Registered.positions4104, «CA:40177.1@RTC40177.1.201410522»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40177.2@RTC40177.2.201410523», Registered.positions4105, «CA:40177.2@RTC40177.2.201410523»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40177.3@RTC40177.3.201410524», Registered.positions4106, «CA:40177.3@RTC40177.3.201410524»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40177.4@RTC40177.4.201410525», Registered.positions4107, «CA:40177.4@RTC40177.4.201410525»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:40177@RTC40177.201410521», Registered.positions4108, «CA:40177@RTC40177.201410521»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41001@RTC41001.1976443», Registered.positions4154, «CA:41001@RTC41001.1976443»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41061@RTC41061.202143275», Registered.positions4209, «CA:41061@RTC41061.202143275»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41073@RTC41073.202143280», Registered.positions4216, «CA:41073@RTC41073.202143280»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41074@RTC41074.202143281», Registered.positions4217, «CA:41074@RTC41074.202143281»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41075@RTC41075.202449971», Registered.positions4218, «CA:41075@RTC41075.202449971»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41083@RTC41083.202143286», Registered.positions4227, «CA:41083@RTC41083.202143286»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41084@RTC41084.202449975», Registered.positions4228, «CA:41084@RTC41084.202449975»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41085@RTC41085.1976443», Registered.positions4229, «CA:41085@RTC41085.1976443»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41086@RTC41086.202143288», Registered.positions4230, «CA:41086@RTC41086.202143288»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41087@RTC41087.202143289», Registered.positions4231, «CA:41087@RTC41087.202143289»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41089@RTC41089.202143291», Registered.positions4233, «CA:41089@RTC41089.202143291»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41090@RTC41090.202143292», Registered.positions4236, «CA:41090@RTC41090.202143292»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41091@RTC41091.202449976», Registered.positions4237, «CA:41091@RTC41091.202449976»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41102@RTC41102.1976443», Registered.positions4252, «CA:41102@RTC41102.1976443»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41106@RTC41106.2021432106», Registered.positions4256, «CA:41106@RTC41106.2021432106»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41108@RTC41108.1976443», Registered.positions4258, «CA:41108@RTC41108.1976443»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41112@RTC41112.1976443», Registered.positions4263, «CA:41112@RTC41112.1976443»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41114.2@RTC41114.2.199860933», Registered.positions4266, «CA:41114.2@RTC41114.2.199860933»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41114.3@RTC41114.3.199860933», Registered.positions4267, «CA:41114.3@RTC41114.3.199860933»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41114@RTC41114.2021432111», Registered.positions4268, «CA:41114@RTC41114.2021432111»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41116@RTC41116.1976443», Registered.positions4270, «CA:41116@RTC41116.1976443»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41117@RTC41117.1982517373», Registered.positions4271, «CA:41117@RTC41117.1982517373»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41127.5@RTC41127.5.2021432124», Registered.positions4284, «CA:41127.5@RTC41127.5.2021432124»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41133.1@RTC41133.1.2021432131», Registered.positions4296, «CA:41133.1@RTC41133.1.2021432131»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41133.2@RTC41133.2.2021432132», Registered.positions4297, «CA:41133.2@RTC41133.2.2021432132»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41133.3@RTC41133.3.2021432133», Registered.positions4298, «CA:41133.3@RTC41133.3.2021432133»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41133.4@RTC41133.4.2021432134», Registered.positions4299, «CA:41133.4@RTC41133.4.2021432134»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:41133@RTC41133.2021432130», Registered.positions4300, «CA:41133@RTC41133.2021432130»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43001@RTC43001.19817563», Registered.positions4409, «CA:43001@RTC43001.19817563»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43171@RTC43171.200092345», Registered.positions4453, «CA:43171@RTC43171.200092345»⟩]

private def assessments6 : List Assessment := [
  ⟨TaxLaw.StatutoryCases.«CA:43301@RTC43301.1984170712», Registered.positions4463, «CA:43301@RTC43301.1984170712»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43302@RTC43302.19817563», Registered.positions4464, «CA:43302@RTC43302.19817563»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43303@RTC43303.1984170713», Registered.positions4465, «CA:43303@RTC43303.1984170713»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43305@RTC43305.19817563», Registered.positions4467, «CA:43305@RTC43305.19817563»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43306@RTC43306.198249634», Registered.positions4468, «CA:43306@RTC43306.198249634»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43307@RTC43307.202449984», Registered.positions4469, «CA:43307@RTC43307.202449984»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43447@RTC43447.1996100312», Registered.positions4498, «CA:43447@RTC43447.1996100312»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43456@RTC43456.199842010», Registered.positions4512, «CA:43456@RTC43456.199842010»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43471@RTC43471.19817563», Registered.positions4513, «CA:43471@RTC43471.19817563»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43476@RTC43476.19817563», Registered.positions4518, «CA:43476@RTC43476.19817563»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43478@RTC43478.198249640», Registered.positions4520, «CA:43478@RTC43478.198249640»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43482@RTC43482.199860937», Registered.positions4522, «CA:43482@RTC43482.199860937»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43483@RTC43483.199860938», Registered.positions4523, «CA:43483@RTC43483.199860938»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43504@RTC43504.19817563», Registered.positions4530, «CA:43504@RTC43504.19817563»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43507.1@RTC43507.1.201410532», Registered.positions4533, «CA:43507.1@RTC43507.1.201410532»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43507.2@RTC43507.2.201410533», Registered.positions4534, «CA:43507.2@RTC43507.2.201410533»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43507.3@RTC43507.3.201410534», Registered.positions4535, «CA:43507.3@RTC43507.3.201410534»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43507.4@RTC43507.4.201410535», Registered.positions4536, «CA:43507.4@RTC43507.4.201410535»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43507@RTC43507.201410531», Registered.positions4538, «CA:43507@RTC43507.201410531»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:43800@RTC43800.199412239», Registered.positions4581, «CA:43800@RTC43800.199412239»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:44000@RTC44000.200349128», Registered.positions4596, «CA:44000@RTC44000.200349128»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45001@RTC45001.199365642», Registered.positions4611, «CA:45001@RTC45001.199365642»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45161@RTC45161.200092352», Registered.positions4642, «CA:45161@RTC45161.200092352»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45301@RTC45301.198713196», Registered.positions4659, «CA:45301@RTC45301.198713196»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45302@RTC45302.198713196», Registered.positions4660, «CA:45302@RTC45302.198713196»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45303@RTC45303.198713196», Registered.positions4661, «CA:45303@RTC45303.198713196»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45305@RTC45305.198713196», Registered.positions4663, «CA:45305@RTC45305.198713196»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45306@RTC45306.198713196», Registered.positions4664, «CA:45306@RTC45306.198713196»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45307@RTC45307.202449992», Registered.positions4665, «CA:45307@RTC45307.202449992»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45608@RTC45608.1996100313», Registered.positions4693, «CA:45608@RTC45608.1996100313»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45656@RTC45656.199842011», Registered.positions4707, «CA:45656@RTC45656.199842011»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45701@RTC45701.198713196», Registered.positions4709, «CA:45701@RTC45701.198713196»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45706@RTC45706.198713196», Registered.positions4714, «CA:45706@RTC45706.198713196»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45708@RTC45708.198713196», Registered.positions4716, «CA:45708@RTC45708.198713196»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45753@RTC45753.199860942», Registered.positions4719, «CA:45753@RTC45753.199860942»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45754@RTC45754.2015303501», Registered.positions4720, «CA:45754@RTC45754.2015303501»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45854@RTC45854.198713196», Registered.positions4726, «CA:45854@RTC45854.198713196»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45855.6.1@RTC45855.6.1.201410537», Registered.positions4728, «CA:45855.6.1@RTC45855.6.1.201410537»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45855.6.2@RTC45855.6.2.201410538», Registered.positions4729, «CA:45855.6.2@RTC45855.6.2.201410538»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45855.6.3@RTC45855.6.3.201410539», Registered.positions4730, «CA:45855.6.3@RTC45855.6.3.201410539»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45855.6.4@RTC45855.6.4.201410540», Registered.positions4731, «CA:45855.6.4@RTC45855.6.4.201410540»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:45855.6@RTC45855.6.201410536», Registered.positions4732, «CA:45855.6@RTC45855.6.201410536»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46001@RTC46001.19913006», Registered.positions4768, «CA:46001@RTC46001.19913006»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46161@RTC46161.200092358», Registered.positions4810, «CA:46161@RTC46161.200092358»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46202@RTC46202.202449996», Registered.positions4815, «CA:46202@RTC46202.202449996»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46254@RTC46254.19913006», Registered.positions4822, «CA:46254@RTC46254.19913006»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46255@RTC46255.2024499100», Registered.positions4823, «CA:46255@RTC46255.2024499100»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46351@RTC46351.19913006», Registered.positions4828, «CA:46351@RTC46351.19913006»⟩]

private def assessments7 : List Assessment := [
  ⟨TaxLaw.StatutoryCases.«CA:46352@RTC46352.19913006», Registered.positions4829, «CA:46352@RTC46352.19913006»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46353@RTC46353.19913006», Registered.positions4830, «CA:46353@RTC46353.19913006»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46355@RTC46355.19913006», Registered.positions4832, «CA:46355@RTC46355.19913006»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46356@RTC46356.19913006», Registered.positions4833, «CA:46356@RTC46356.19913006»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46357@RTC46357.2024499102», Registered.positions4834, «CA:46357@RTC46357.2024499102»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46463@RTC46463.1996100314», Registered.positions4860, «CA:46463@RTC46463.1996100314»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46503@RTC46503.19913006», Registered.positions4872, «CA:46503@RTC46503.19913006»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46507@RTC46507.199842012», Registered.positions4876, «CA:46507@RTC46507.199842012»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46521@RTC46521.19913006», Registered.positions4880, «CA:46521@RTC46521.19913006»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46526@RTC46526.19913006», Registered.positions4885, «CA:46526@RTC46526.19913006»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46528@RTC46528.19913006», Registered.positions4887, «CA:46528@RTC46528.19913006»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46542@RTC46542.199860945», Registered.positions4895, «CA:46542@RTC46542.199860945»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46543@RTC46543.199860946», Registered.positions4896, «CA:46543@RTC46543.199860946»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46605@RTC46605.19913006», Registered.positions4918, «CA:46605@RTC46605.19913006»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46607.1@RTC46607.1.201410542», Registered.positions4920, «CA:46607.1@RTC46607.1.201410542»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46607.2@RTC46607.2.201410543», Registered.positions4921, «CA:46607.2@RTC46607.2.201410543»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46607.3@RTC46607.3.201410544», Registered.positions4922, «CA:46607.3@RTC46607.3.201410544»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46607.4@RTC46607.4.201410545», Registered.positions4923, «CA:46607.4@RTC46607.4.201410545»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:46607@RTC46607.201410541», Registered.positions4924, «CA:46607@RTC46607.201410541»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:4807@RTC4807.199849725», Registered.positions5016, «CA:4807@RTC4807.199849725»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50101@RTC50101.198914426», Registered.positions5086, «CA:50101@RTC50101.198914426»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50112.8@RTC50112.8.200092365», Registered.positions5108, «CA:50112.8@RTC50112.8.200092365»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50114@RTC50114.1990136654», Registered.positions5114, «CA:50114@RTC50114.1990136654»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50115@RTC50115.198914426», Registered.positions5115, «CA:50115@RTC50115.198914426»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50116@RTC50116.198914426», Registered.positions5116, «CA:50116@RTC50116.198914426»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50118@RTC50118.198914426», Registered.positions5118, «CA:50118@RTC50118.198914426»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50119@RTC50119.1990136655», Registered.positions5119, «CA:50119@RTC50119.1990136655»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50120@RTC50120.2024499108», Registered.positions5124, «CA:50120@RTC50120.2024499108»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50138.5@RTC50138.5.1996100315», Registered.positions5144, «CA:50138.5@RTC50138.5.1996100315»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50142.2@RTC50142.2.199842013», Registered.positions5159, «CA:50142.2@RTC50142.2.199842013»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50143@RTC50143.198914426», Registered.positions5161, «CA:50143@RTC50143.198914426»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50148@RTC50148.198914426», Registered.positions5167, «CA:50148@RTC50148.198914426»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50149@RTC50149.198914426», Registered.positions5168, «CA:50149@RTC50149.198914426»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50150.1@RTC50150.1.199860949», Registered.positions5170, «CA:50150.1@RTC50150.1.199860949»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50150.2@RTC50150.2.199860950», Registered.positions5171, «CA:50150.2@RTC50150.2.199860950»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50155.6.1@RTC50155.6.1.201410547», Registered.positions5179, «CA:50155.6.1@RTC50155.6.1.201410547»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50155.6.2@RTC50155.6.2.201410548», Registered.positions5180, «CA:50155.6.2@RTC50155.6.2.201410548»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50155.6.3@RTC50155.6.3.201410549», Registered.positions5181, «CA:50155.6.3@RTC50155.6.3.201410549»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50155.6.4@RTC50155.6.4.201410550», Registered.positions5182, «CA:50155.6.4@RTC50155.6.4.201410550»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50155.6@RTC50155.6.201410546», Registered.positions5183, «CA:50155.6@RTC50155.6.201410546»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:50155@RTC50155.198914426», Registered.positions5184, «CA:50155@RTC50155.198914426»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:55001@RTC55001.20131772», Registered.positions5334, «CA:55001@RTC55001.20131772»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:55051@RTC55051.200092371», Registered.positions5352, «CA:55051@RTC55051.200092371»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:55081@RTC55081.19924071», Registered.positions5359, «CA:55081@RTC55081.19924071»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:55082@RTC55082.19924071», Registered.positions5360, «CA:55082@RTC55082.19924071»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:55083@RTC55083.19924071», Registered.positions5361, «CA:55083@RTC55083.19924071»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:55085@RTC55085.19924071», Registered.positions5363, «CA:55085@RTC55085.19924071»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:55086@RTC55086.19924071», Registered.positions5364, «CA:55086@RTC55086.19924071»⟩]

private def assessments8 : List Assessment := [
  ⟨TaxLaw.StatutoryCases.«CA:55087@RTC55087.2024499115», Registered.positions5365, «CA:55087@RTC55087.2024499115»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:55208@RTC55208.1996100316», Registered.positions5389, «CA:55208@RTC55208.1996100316»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:55226@RTC55226.199842014», Registered.positions5403, «CA:55226@RTC55226.199842014»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:55246@RTC55246.19924071», Registered.positions5408, «CA:55246@RTC55246.19924071»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:55248@RTC55248.19924071», Registered.positions5410, «CA:55248@RTC55248.19924071»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:55262@RTC55262.199860953», Registered.positions5413, «CA:55262@RTC55262.199860953»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:55304@RTC55304.19924071», Registered.positions5419, «CA:55304@RTC55304.19924071»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:55306.1@RTC55306.1.201410552», Registered.positions5421, «CA:55306.1@RTC55306.1.201410552»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:55306.2@RTC55306.2.201410553», Registered.positions5422, «CA:55306.2@RTC55306.2.201410553»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:55306.3@RTC55306.3.201410554», Registered.positions5423, «CA:55306.3@RTC55306.3.201410554»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:55306.4@RTC55306.4.201410555», Registered.positions5424, «CA:55306.4@RTC55306.4.201410555»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:55306@RTC55306.201410551», Registered.positions5425, «CA:55306@RTC55306.201410551»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:5800@RTC5800.19917962», Registered.positions5490, «CA:5800@RTC5800.19917962»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:5900@RTC5900.199338710», Registered.positions5509, «CA:5900@RTC5900.199338710»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60001@RTC60001.199491217», Registered.positions5522, «CA:60001@RTC60001.199491217»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6001@RTC6001.194136», Registered.positions5541, «CA:6001@RTC6001.194136»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6005@RTC6005.1994120046», Registered.positions5586, «CA:6005@RTC6005.1994120046»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6006.1@RTC6006.1.19652», Registered.positions5587, «CA:6006.1@RTC6006.1.19652»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6006.3@RTC6006.3.19868251», Registered.positions5588, «CA:6006.3@RTC6006.3.19868251»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6006.6@RTC6006.6.19571482», Registered.positions5590, «CA:6006.6@RTC6006.6.19571482»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6006@RTC6006.19879153», Registered.positions5596, «CA:6006@RTC6006.19879153»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6006@RTC6006.2026232», Registered.positions5597, «CA:6006@RTC6006.2026232»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6007.5@RTC6007.5.1955795», Registered.positions5598, «CA:6007.5@RTC6007.5.1955795»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6007@RTC6007.20154272», Registered.positions5599, «CA:6007@RTC6007.20154272»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6008@RTC6008.194136», Registered.positions5600, «CA:6008@RTC6008.194136»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6009.1@RTC6009.1.19805461», Registered.positions5601, «CA:6009.1@RTC6009.1.19805461»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6009.2@RTC6009.2.20154273», Registered.positions5602, «CA:6009.2@RTC6009.2.20154273»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6009.5@RTC6009.5.2026234», Registered.positions5603, «CA:6009.5@RTC6009.5.2026234»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6009@RTC6009.19652», Registered.positions5604, «CA:6009@RTC6009.19652»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6009@RTC6009.2026233», Registered.positions5605, «CA:6009@RTC6009.2026233»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6010.1@RTC6010.1.19652», Registered.positions5609, «CA:6010.1@RTC6010.1.19652»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6010.5.1@RTC6010.5.1.2026237», Registered.positions5614, «CA:6010.5.1@RTC6010.5.1.2026237»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6010.5@RTC6010.5.19651960», Registered.positions5616, «CA:6010.5@RTC6010.5.19651960»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6010.5@RTC6010.5.2026236», Registered.positions5617, «CA:6010.5@RTC6010.5.2026236»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6010.7@RTC6010.7.19781211», Registered.positions5620, «CA:6010.7@RTC6010.7.19781211»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6010.9@RTC6010.9.2026238», Registered.positions5624, «CA:6010.9@RTC6010.9.2026238»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6010@RTC6010.19879154», Registered.positions5636, «CA:6010@RTC6010.19879154»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6010@RTC6010.2026235», Registered.positions5637, «CA:6010@RTC6010.2026235»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6013@RTC6013.194136», Registered.positions5666, «CA:6013@RTC6013.194136»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6014@RTC6014.19831841», Registered.positions5671, «CA:6014@RTC6014.19831841»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6015@RTC6015.1991851», Registered.positions5675, «CA:6015@RTC6015.1991851»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6016.1@RTC6016.1.20262310», Registered.positions5676, «CA:6016.1@RTC6016.1.20262310»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6016.2@RTC6016.2.20262311», Registered.positions5677, «CA:6016.2@RTC6016.2.20262311»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6016.3@RTC6016.3.19711777», Registered.positions5678, «CA:6016.3@RTC6016.3.19711777»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6016.5@RTC6016.5.19651960», Registered.positions5679, «CA:6016.5@RTC6016.5.19651960»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6016@RTC6016.194136», Registered.positions5683, «CA:6016@RTC6016.194136»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6016@RTC6016.2026239», Registered.positions5684, «CA:6016@RTC6016.2026239»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60173@RTC60173.199491217», Registered.positions5687, «CA:60173@RTC60173.199491217»⟩]

private def assessments9 : List Assessment := [
  ⟨TaxLaw.StatutoryCases.«CA:6017@RTC6017.194136», Registered.positions5688, «CA:6017@RTC6017.194136»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6019@RTC6019.1951870», Registered.positions5706, «CA:6019@RTC6019.1951870»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6023@RTC6023.19711777», Registered.positions5732, «CA:6023@RTC6023.19711777»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6024@RTC6024.19711777», Registered.positions5733, «CA:6024@RTC6024.19711777»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60251@RTC60251.200092376», Registered.positions5735, «CA:60251@RTC60251.200092376»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6025@RTC6025.20037021», Registered.positions5738, «CA:6025@RTC6025.20037021»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60303@RTC60303.199491217», Registered.positions5746, «CA:60303@RTC60303.199491217»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60304@RTC60304.199491217», Registered.positions5747, «CA:60304@RTC60304.199491217»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60311@RTC60311.2024499119», Registered.positions5750, «CA:60311@RTC60311.2024499119»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60312@RTC60312.199491217», Registered.positions5751, «CA:60312@RTC60312.199491217»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60313@RTC60313.199491217», Registered.positions5752, «CA:60313@RTC60313.199491217»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60340@RTC60340.2024499123», Registered.positions5768, «CA:60340@RTC60340.2024499123»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60350@RTC60350.199491217», Registered.positions5769, «CA:60350@RTC60350.199491217»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60351@RTC60351.199491217», Registered.positions5770, «CA:60351@RTC60351.199491217»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60352@RTC60352.199491217», Registered.positions5771, «CA:60352@RTC60352.199491217»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60354@RTC60354.199491217», Registered.positions5773, «CA:60354@RTC60354.199491217»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60355@RTC60355.199491217», Registered.positions5774, «CA:60355@RTC60355.199491217»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6040@RTC6040.201952», Registered.positions5792, «CA:6040@RTC6040.201952»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60422@RTC60422.199491217», Registered.positions5799, «CA:60422@RTC60422.199491217»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60492@RTC60492.1996100317», Registered.positions5828, «CA:60492@RTC60492.1996100317»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6051.5@RTC6051.5.200324.12», Registered.positions5853, «CA:6051.5@RTC6051.5.200324.12»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6051.6@RTC6051.6.2003134», Registered.positions5854, «CA:6051.6@RTC6051.6.2003134»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60523@RTC60523.199491217», Registered.positions5865, «CA:60523@RTC60523.199491217»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60525@RTC60525.199842015», Registered.positions5867, «CA:60525@RTC60525.199842015»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6052@RTC6052.20262312», Registered.positions5868, «CA:6052@RTC6052.20262312»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60541@RTC60541.199491217», Registered.positions5869, «CA:60541@RTC60541.199491217»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60546@RTC60546.199491217», Registered.positions5874, «CA:60546@RTC60546.199491217»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60548@RTC60548.199491217», Registered.positions5876, «CA:60548@RTC60548.199491217»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6054@RTC6054.20262313», Registered.positions5877, «CA:6054@RTC6054.20262313»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6055@RTC6055.20243410», Registered.positions5878, «CA:6055@RTC6055.20243410»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60562@RTC60562.199860958», Registered.positions5881, «CA:60562@RTC60562.199860958»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60563@RTC60563.199860959», Registered.positions5882, «CA:60563@RTC60563.199860959»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60610@RTC60610.199491217», Registered.positions5895, «CA:60610@RTC60610.199491217»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60611.1@RTC60611.1.201410557», Registered.positions5896, «CA:60611.1@RTC60611.1.201410557»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60611.2@RTC60611.2.201410558», Registered.positions5897, «CA:60611.2@RTC60611.2.201410558»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60611.3@RTC60611.3.201410559», Registered.positions5898, «CA:60611.3@RTC60611.3.201410559»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60611.4@RTC60611.4.201410560», Registered.positions5899, «CA:60611.4@RTC60611.4.201410560»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:60611@RTC60611.201410556», Registered.positions5900, «CA:60611@RTC60611.201410556»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6201.55@RTC6201.55.20262314», Registered.positions6019, «CA:6201.55@RTC6201.55.20262314»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6201.5@RTC6201.5.200324.14», Registered.positions6020, «CA:6201.5@RTC6201.5.200324.14»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6201.6@RTC6201.6.2003136», Registered.positions6021, «CA:6201.6@RTC6201.6.2003136»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6201.7@RTC6201.7.2009183», Registered.positions6022, «CA:6201.7@RTC6201.7.2009183»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6203.5@RTC6203.5.20243412», Registered.positions6030, «CA:6203.5@RTC6203.5.20243412»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6362.4@RTC6362.4.20262315», Registered.positions6108, «CA:6362.4@RTC6362.4.20262315»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6372.1@RTC6372.1.20262317», Registered.positions6149, «CA:6372.1@RTC6372.1.20262317»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6372@RTC6372.20262316», Registered.positions6150, «CA:6372@RTC6372.20262316»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6406@RTC6406.20262318», Registered.positions6186, «CA:6406@RTC6406.20262318»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6479.4@RTC6479.4.19914734», Registered.positions6221, «CA:6479.4@RTC6479.4.19914734»⟩]

private def assessments10 : List Assessment := [
  ⟨TaxLaw.StatutoryCases.«CA:6484@RTC6484.194136», Registered.positions6236, «CA:6484@RTC6484.194136»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6485@RTC6485.194136», Registered.positions6238, «CA:6485@RTC6485.194136»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6486@RTC6486.20244992», Registered.positions6239, «CA:6486@RTC6486.20244992»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6514@RTC6514.1941247», Registered.positions6256, «CA:6514@RTC6514.1941247»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6515@RTC6515.202449910», Registered.positions6257, «CA:6515@RTC6515.202449910»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6539@RTC6539.202449911», Registered.positions6262, «CA:6539@RTC6539.202449911»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6561.5@RTC6561.5.1967881», Registered.positions6263, «CA:6561.5@RTC6561.5.1967881»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6561@RTC6561.1982454149», Registered.positions6264, «CA:6561@RTC6561.1982454149»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6562@RTC6562.194136», Registered.positions6265, «CA:6562@RTC6562.194136»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6564@RTC6564.194136», Registered.positions6267, «CA:6564@RTC6564.194136»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6565@RTC6565.194136», Registered.positions6268, «CA:6565@RTC6565.194136»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6566@RTC6566.202449912», Registered.positions6269, «CA:6566@RTC6566.202449912»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6712@RTC6712.194136», Registered.positions6289, «CA:6712@RTC6712.194136»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6713@RTC6713.19741516», Registered.positions6290, «CA:6713@RTC6713.19741516»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6831@RTC6831.199610034.5», Registered.positions6330, «CA:6831@RTC6831.199610034.5»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6904@RTC6904.1987385», Registered.positions6357, «CA:6904@RTC6904.1987385»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6908@RTC6908.1968540», Registered.positions6361, «CA:6908@RTC6908.1968540»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6931@RTC6931.194136», Registered.positions6363, «CA:6931@RTC6931.194136»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6935@RTC6935.1945926», Registered.positions6367, «CA:6935@RTC6935.1945926»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6937@RTC6937.194136», Registered.positions6369, «CA:6937@RTC6937.194136»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6962@RTC6962.194136», Registered.positions6371, «CA:6962@RTC6962.194136»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:6963@RTC6963.194136», Registered.positions6372, «CA:6963@RTC6963.194136»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7051.3@RTC7051.3.20262319», Registered.positions6381, «CA:7051.3@RTC7051.3.20262319»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7058@RTC7058.1974610», Registered.positions6393, «CA:7058@RTC7058.1974610»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7076.1@RTC7076.1.2003871», Registered.positions6402, «CA:7076.1@RTC7076.1.2003871»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7076.2@RTC7076.2.2003871», Registered.positions6403, «CA:7076.2@RTC7076.2.2003871»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7076.3@RTC7076.3.2003871», Registered.positions6404, «CA:7076.3@RTC7076.3.2003871»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7076.4@RTC7076.4.2003871», Registered.positions6405, «CA:7076.4@RTC7076.4.2003871»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7076@RTC7076.2003871», Registered.positions6406, «CA:7076@RTC7076.2003871»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7080@RTC7080.198815741», Registered.positions6410, «CA:7080@RTC7080.198815741»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7200@RTC7200.19551311», Registered.positions6459, «CA:7200@RTC7200.19551311»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7202.1@RTC7202.1.20262320», Registered.positions6461, «CA:7202.1@RTC7202.1.20262320»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7221@RTC7221.19977024», Registered.positions6487, «CA:7221@RTC7221.19977024»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7251@RTC7251.196924», Registered.positions6506, «CA:7251@RTC7251.196924»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7254@RTC7254.20262321», Registered.positions6509, «CA:7254@RTC7254.20262321»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7284.8@RTC7284.8.2018611», Registered.positions6555, «CA:7284.8@RTC7284.8.2018611»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7301@RTC7301.200010532», Registered.positions6664, «CA:7301@RTC7301.200010532»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:741@RTC741.1976877», Registered.positions6756, «CA:741@RTC741.1976877»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:747@RTC747.1976877», Registered.positions6767, «CA:747@RTC747.1976877»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7493@RTC7493.2000105310», Registered.positions6773, «CA:7493@RTC7493.2000105310»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7659.91@RTC7659.91.200125113», Registered.positions6854, «CA:7659.91@RTC7659.91.200125113»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7662@RTC7662.2000105312», Registered.positions6861, «CA:7662@RTC7662.2000105312»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7663@RTC7663.2000105312», Registered.positions6862, «CA:7663@RTC7663.2000105312»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7671@RTC7671.202449917», Registered.positions6864, «CA:7671@RTC7671.202449917»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7672@RTC7672.2000105312», Registered.positions6865, «CA:7672@RTC7672.2000105312»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7673@RTC7673.2000105312», Registered.positions6866, «CA:7673@RTC7673.2000105312»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7707@RTC7707.2000105312», Registered.positions6881, «CA:7707@RTC7707.2000105312»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7710.5@RTC7710.5.2000105312», Registered.positions6882, «CA:7710.5@RTC7710.5.2000105312»⟩]

private def assessments11 : List Assessment := [
  ⟨TaxLaw.StatutoryCases.«CA:7710@RTC7710.2000105312», Registered.positions6883, «CA:7710@RTC7710.2000105312»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7711@RTC7711.2000105312», Registered.positions6885, «CA:7711@RTC7711.2000105312»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7712@RTC7712.2000105312», Registered.positions6886, «CA:7712@RTC7712.2000105312»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7713@RTC7713.2000105312», Registered.positions6887, «CA:7713@RTC7713.2000105312»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7864@RTC7864.19741516», Registered.positions6906, «CA:7864@RTC7864.19741516»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:7983@RTC7983.199860913», Registered.positions6929, «CA:7983@RTC7983.199860913»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8129@RTC8129.194137», Registered.positions6952, «CA:8129@RTC8129.194137»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8131@RTC8131.19984202», Registered.positions6954, «CA:8131@RTC8131.19984202»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8146@RTC8146.2000105336», Registered.positions6955, «CA:8146@RTC8146.2000105336»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8150@RTC8150.2000105337», Registered.positions6960, «CA:8150@RTC8150.2000105337»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8152@RTC8152.2000105338», Registered.positions6962, «CA:8152@RTC8152.2000105338»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8172@RTC8172.199860915», Registered.positions6964, «CA:8172@RTC8172.199860915»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8173@RTC8173.199860916», Registered.positions6965, «CA:8173@RTC8173.199860916»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8256@RTC8256.1974610», Registered.positions6974, «CA:8256@RTC8256.1974610»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8258.1@RTC8258.1.20141052», Registered.positions6976, «CA:8258.1@RTC8258.1.20141052»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8258.2@RTC8258.2.20141053», Registered.positions6977, «CA:8258.2@RTC8258.2.20141053»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8258.3@RTC8258.3.20141054», Registered.positions6978, «CA:8258.3@RTC8258.3.20141054»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8258.4@RTC8258.4.20141055», Registered.positions6979, «CA:8258.4@RTC8258.4.20141055»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8258@RTC8258.20141051», Registered.positions6980, «CA:8258@RTC8258.20141051»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8601@RTC8601.194138», Registered.positions7058, «CA:8601@RTC8601.194138»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8761@RTC8761.200092311», Registered.positions7126, «CA:8761@RTC8761.200092311»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8779@RTC8779.19572129», Registered.positions7132, «CA:8779@RTC8779.19572129»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8780@RTC8780.19572129», Registered.positions7133, «CA:8780@RTC8780.19572129»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8781@RTC8781.202449922», Registered.positions7134, «CA:8781@RTC8781.202449922»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8804@RTC8804.1963556», Registered.positions7141, «CA:8804@RTC8804.1963556»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8805@RTC8805.202449926», Registered.positions7142, «CA:8805@RTC8805.202449926»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8829@RTC8829.202449927», Registered.positions7147, «CA:8829@RTC8829.202449927»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8851.5@RTC8851.5.1967881», Registered.positions7148, «CA:8851.5@RTC8851.5.1967881»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8851@RTC8851.1984193115», Registered.positions7149, «CA:8851@RTC8851.1984193115»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8852@RTC8852.19572129», Registered.positions7151, «CA:8852@RTC8852.19572129»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8853@RTC8853.202449928», Registered.positions7152, «CA:8853@RTC8853.202449928»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8854@RTC8854.19547», Registered.positions7153, «CA:8854@RTC8854.19547»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8855@RTC8855.202449929», Registered.positions7154, «CA:8855@RTC8855.202449929»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:8972@RTC8972.19741516», Registered.positions7171, «CA:8972@RTC8972.19741516»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:9032@RTC9032.199610035», Registered.positions7194, «CA:9032@RTC9032.199610035»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:9153@RTC9153.194138», Registered.positions7206, «CA:9153@RTC9153.194138»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:9156@RTC9156.19984203», Registered.positions7208, «CA:9156@RTC9156.19984203»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:9171@RTC9171.1941870», Registered.positions7209, «CA:9171@RTC9171.1941870»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:9175@RTC9175.194138», Registered.positions7215, «CA:9175@RTC9175.194138»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:9182@RTC9182.199860920», Registered.positions7217, «CA:9182@RTC9182.199860920»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:9183@RTC9183.199860921», Registered.positions7218, «CA:9183@RTC9183.199860921»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:9257@RTC9257.1974610», Registered.positions7229, «CA:9257@RTC9257.1974610»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:9259.1@RTC9259.1.20141057», Registered.positions7231, «CA:9259.1@RTC9259.1.20141057»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:9259.2@RTC9259.2.20141058», Registered.positions7232, «CA:9259.2@RTC9259.2.20141058»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:9259.3@RTC9259.3.20141059», Registered.positions7233, «CA:9259.3@RTC9259.3.20141059»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:9259.4@RTC9259.4.201410510», Registered.positions7234, «CA:9259.4@RTC9259.4.201410510»⟩,
  ⟨TaxLaw.StatutoryCases.«CA:9259@RTC9259.20141056», Registered.positions7235, «CA:9259@RTC9259.20141056»⟩,
  ⟨TaxLaw.StatutoryCases.«US:1023», Registered.positions7397, «US:1023»⟩]

private def assessments12 : List Assessment := [
  ⟨TaxLaw.StatutoryCases.«US:1063», Registered.positions7424, «US:1063»⟩,
  ⟨TaxLaw.StatutoryCases.«US:11», Registered.positions7430, «US:11»⟩,
  ⟨TaxLaw.StatutoryCases.«US:111», Registered.positions7432, «US:111»⟩,
  ⟨TaxLaw.StatutoryCases.«US:12», Registered.positions7438, «US:12»⟩,
  ⟨TaxLaw.StatutoryCases.«US:1211», Registered.positions7441, «US:1211»⟩,
  ⟨TaxLaw.StatutoryCases.«US:1212», Registered.positions7442, «US:1212»⟩,
  ⟨TaxLaw.StatutoryCases.«US:1222», Registered.positions7445, «US:1222»⟩,
  ⟨TaxLaw.StatutoryCases.«US:139M», Registered.positions7569, «US:139M»⟩,
  ⟨TaxLaw.StatutoryCases.«US:1411», Registered.positions7577, «US:1411»⟩,
  ⟨TaxLaw.StatutoryCases.«US:1505», Registered.positions7606, «US:1505»⟩,
  ⟨TaxLaw.StatutoryCases.«US:151», Registered.positions7607, «US:151»⟩,
  ⟨TaxLaw.StatutoryCases.«US:153», Registered.positions7609, «US:153»⟩,
  ⟨TaxLaw.StatutoryCases.«US:164», Registered.positions7616, «US:164»⟩,
  ⟨TaxLaw.StatutoryCases.«US:165», Registered.positions7617, «US:165»⟩,
  ⟨TaxLaw.StatutoryCases.«US:2046», Registered.positions7675, «US:2046»⟩,
  ⟨TaxLaw.StatutoryCases.«US:224», Registered.positions7712, «US:224»⟩,
  ⟨TaxLaw.StatutoryCases.«US:225», Registered.positions7713, «US:225»⟩,
  ⟨TaxLaw.StatutoryCases.«US:226», Registered.positions7714, «US:226»⟩,
  ⟨TaxLaw.StatutoryCases.«US:275», Registered.positions7794, «US:275»⟩,
  ⟨TaxLaw.StatutoryCases.«US:3128», Registered.positions7833, «US:3128»⟩,
  ⟨TaxLaw.StatutoryCases.«US:3233», Registered.positions7849, «US:3233»⟩,
  ⟨TaxLaw.StatutoryCases.«US:3311», Registered.positions7863, «US:3311»⟩,
  ⟨TaxLaw.StatutoryCases.«US:37», Registered.positions7903, «US:37»⟩,
  ⟨TaxLaw.StatutoryCases.«US:4084», Registered.positions7934, «US:4084»⟩,
  ⟨TaxLaw.StatutoryCases.«US:4227», Registered.positions7977, «US:4227»⟩,
  ⟨TaxLaw.StatutoryCases.«US:4405», Registered.positions8011, «US:4405»⟩,
  ⟨TaxLaw.StatutoryCases.«US:4414», Registered.positions8016, «US:4414»⟩,
  ⟨TaxLaw.StatutoryCases.«US:4484», Registered.positions8035, «US:4484»⟩,
  ⟨TaxLaw.StatutoryCases.«US:5», Registered.positions8164, «US:5»⟩,
  ⟨TaxLaw.StatutoryCases.«US:5003», Registered.positions8173, «US:5003»⟩,
  ⟨TaxLaw.StatutoryCases.«US:5045», Registered.positions8189, «US:5045»⟩,
  ⟨TaxLaw.StatutoryCases.«US:5068», Registered.positions8204, «US:5068»⟩,
  ⟨TaxLaw.StatutoryCases.«US:5182», Registered.positions8236, «US:5182»⟩,
  ⟨TaxLaw.StatutoryCases.«US:5216», Registered.positions8250, «US:5216»⟩,
  ⟨TaxLaw.StatutoryCases.«US:5244», Registered.positions8261, «US:5244»⟩,
  ⟨TaxLaw.StatutoryCases.«US:5403», Registered.positions8320, «US:5403»⟩,
  ⟨TaxLaw.StatutoryCases.«US:5512», Registered.positions8343, «US:5512»⟩,
  ⟨TaxLaw.StatutoryCases.«US:5558», Registered.positions8351, «US:5558»⟩,
  ⟨TaxLaw.StatutoryCases.«US:5663», Registered.positions8379, «US:5663»⟩,
  ⟨TaxLaw.StatutoryCases.«US:591», Registered.positions8451, «US:591»⟩,
  ⟨TaxLaw.StatutoryCases.«US:594», Registered.positions8453, «US:594»⟩,
  ⟨TaxLaw.StatutoryCases.«US:6117», Registered.positions8569, «US:6117»⟩,
  ⟨TaxLaw.StatutoryCases.«US:6207», Registered.positions8593, «US:6207»⟩,
  ⟨TaxLaw.StatutoryCases.«US:6216», Registered.positions8599, «US:6216»⟩,
  ⟨TaxLaw.StatutoryCases.«US:63», Registered.positions8612, «US:63»⟩,
  ⟨TaxLaw.StatutoryCases.«US:6327», Registered.positions8636, «US:6327»⟩,
  ⟨TaxLaw.StatutoryCases.«US:6422», Registered.positions8677, «US:6422»⟩,
  ⟨TaxLaw.StatutoryCases.«US:6533», Registered.positions8709, «US:6533»⟩]

private def assessments13 : List Assessment := [
  ⟨TaxLaw.StatutoryCases.«US:6612», Registered.positions8716, «US:6612»⟩,
  ⟨TaxLaw.StatutoryCases.«US:6864», Registered.positions8825, «US:6864»⟩,
  ⟨TaxLaw.StatutoryCases.«US:6904», Registered.positions8833, «US:6904»⟩,
  ⟨TaxLaw.StatutoryCases.«US:7012», Registered.positions8840, «US:7012»⟩,
  ⟨TaxLaw.StatutoryCases.«US:7103», Registered.positions8851, «US:7103»⟩,
  ⟨TaxLaw.StatutoryCases.«US:7124», Registered.positions8855, «US:7124»⟩,
  ⟨TaxLaw.StatutoryCases.«US:7328», Registered.positions8903, «US:7328»⟩,
  ⟨TaxLaw.StatutoryCases.«US:7410», Registered.positions8925, «US:7410»⟩,
  ⟨TaxLaw.StatutoryCases.«US:7437», Registered.positions8945, «US:7437»⟩,
  ⟨TaxLaw.StatutoryCases.«US:7465», Registered.positions8970, «US:7465»⟩,
  ⟨TaxLaw.StatutoryCases.«US:7487», Registered.positions8989, «US:7487»⟩,
  ⟨TaxLaw.StatutoryCases.«US:7703», Registered.positions9055, «US:7703»⟩,
  ⟨TaxLaw.StatutoryCases.«US:7806», Registered.positions9064, «US:7806»⟩,
  ⟨TaxLaw.StatutoryCases.«US:801», Registered.positions9084, «US:801»⟩,
  ⟨TaxLaw.StatutoryCases.«US:841», Registered.positions9108, «US:841»⟩,
  ⟨TaxLaw.StatutoryCases.«US:843», Registered.positions9110, «US:843»⟩,
  ⟨TaxLaw.StatutoryCases.«US:845», Registered.positions9111, «US:845»⟩,
  ⟨TaxLaw.StatutoryCases.«US:878», Registered.positions9148, «US:878»⟩,
  ⟨TaxLaw.StatutoryCases.«US:885», Registered.positions9155, «US:885»⟩,
  ⟨TaxLaw.StatutoryCases.«US:9001», Registered.positions9166, «US:9001»⟩,
  ⟨TaxLaw.StatutoryCases.«US:9031», Registered.positions9180, «US:9031»⟩,
  ⟨TaxLaw.StatutoryCases.«US:9500», Registered.positions9206, «US:9500»⟩,
  ⟨TaxLaw.StatutoryCases.«US:9834», Registered.positions9270, «US:9834»⟩]

def assessments : List Assessment := [assessments0, assessments1, assessments2, assessments3, assessments4, assessments5, assessments6, assessments7, assessments8, assessments9, assessments10, assessments11, assessments12, assessments13].flatten
private def literals0 : List (Lean.Json × Lean.Json) := [
  readBack «CA:10701@RTC10701.194140».site «CA:10701@RTC10701.194140».input «CA:10701@RTC10701.194140».expected,
  readBack «CA:11201@RTC11201.19781209».site «CA:11201@RTC11201.19781209».input «CA:11201@RTC11201.19781209».expected,
  readBack «CA:11472@RTC11472.19986958».site «CA:11472@RTC11472.19986958».input «CA:11472@RTC11472.19986958».expected,
  readBack «CA:11473@RTC11473.19986959».site «CA:11473@RTC11473.19986959».input «CA:11473@RTC11473.19986959».expected,
  readBack «CA:11554@RTC11554.194141».site «CA:11554@RTC11554.194141».input «CA:11554@RTC11554.194141».expected,
  readBack «CA:11571@RTC11571.194141».site «CA:11571@RTC11571.194141».input «CA:11571@RTC11571.194141».expected,
  readBack «CA:11575@RTC11575.194141».site «CA:11575@RTC11575.194141».input «CA:11575@RTC11575.194141».expected,
  readBack «CA:11577@RTC11577.1945501».site «CA:11577@RTC11577.1945501».input «CA:11577@RTC11577.1945501».expected,
  readBack «CA:11901@RTC11901.196817».site «CA:11901@RTC11901.196817».input «CA:11901@RTC11901.196817».expected,
  readBack «CA:12428@RTC12428.20133367».site «CA:12428@RTC12428.20133367».input «CA:12428@RTC12428.20133367».expected,
  readBack «CA:12429@RTC12429.20133370».site «CA:12429@RTC12429.20133370».input «CA:12429@RTC12429.20133370».expected,
  readBack «CA:12431@RTC12431.20133373».site «CA:12431@RTC12431.20133373».input «CA:12431@RTC12431.20133373».expected,
  readBack «CA:12434@RTC12434.20133379».site «CA:12434@RTC12434.20133379».input «CA:12434@RTC12434.20133379».expected,
  readBack «CA:12633@RTC12633.1961740».site «CA:12633@RTC12633.1961740».input «CA:12633@RTC12633.1961740».expected,
  readBack «CA:12634@RTC12634.1961740».site «CA:12634@RTC12634.1961740».input «CA:12634@RTC12634.1961740».expected,
  readBack «CA:12635@RTC12635.1961740».site «CA:12635@RTC12635.1961740».input «CA:12635@RTC12635.1961740».expected,
  readBack «CA:12677@RTC12677.1941113».site «CA:12677@RTC12677.1941113».input «CA:12677@RTC12677.1941113».expected,
  readBack «CA:12678@RTC12678.1941113».site «CA:12678@RTC12678.1941113».input «CA:12678@RTC12678.1941113».expected,
  readBack «CA:12680@RTC12680.19741516».site «CA:12680@RTC12680.19741516».input «CA:12680@RTC12680.19741516».expected,
  readBack «CA:12979@RTC12979.1961740».site «CA:12979@RTC12979.1961740».input «CA:12979@RTC12979.1961740».expected,
  readBack «CA:12984@RTC12984.201333127».site «CA:12984@RTC12984.201333127».input «CA:12984@RTC12984.201333127».expected,
  readBack «CA:13101@RTC13101.1961740».site «CA:13101@RTC13101.1961740».input «CA:13101@RTC13101.1961740».expected,
  readBack «CA:13106@RTC13106.1961740».site «CA:13106@RTC13106.1961740».input «CA:13106@RTC13106.1961740».expected,
  readBack «CA:13108@RTC13108.201333130».site «CA:13108@RTC13108.201333130».input «CA:13108@RTC13108.201333130».expected,
  readBack «CA:13201@RTC13201.199311423».site «CA:13201@RTC13201.199311423».input «CA:13201@RTC13201.199311423».expected,
  readBack «CA:13810.3@RTC13810.3.1982153515».site «CA:13810.3@RTC13810.3.1982153515».input «CA:13810.3@RTC13810.3.1982153515».expected,
  readBack «CA:13820.12@RTC13820.12.1982153515».site «CA:13820.12@RTC13820.12.1982153515».input «CA:13820.12@RTC13820.12.1982153515».expected,
  readBack «CA:16700@RTC16700.19771079».site «CA:16700@RTC16700.19771079».input «CA:16700@RTC16700.19771079».expected,
  readBack «CA:17001@RTC17001.1955939».site «CA:17001@RTC17001.1955939».input «CA:17001@RTC17001.1955939».expected,
  readBack «CA:17016@RTC17016.1955939».site «CA:17016@RTC17016.1955939».input «CA:17016@RTC17016.1955939».expected,
  readBack «CA:17024.5@RTC17024.5.20262361».site «CA:17024.5@RTC17024.5.20262361».input «CA:17024.5@RTC17024.5.20262361».expected,
  readBack «CA:17034@RTC17034.19938777.1».site «CA:17034@RTC17034.19938777.1».input «CA:17034@RTC17034.19938777.1».expected,
  readBack «CA:17043@RTC17043.200412».site «CA:17043@RTC17043.200412».input «CA:17043@RTC17043.200412».expected,
  readBack «CA:17062.3@RTC17062.3.20252319».site «CA:17062.3@RTC17062.3.20252319».input «CA:17062.3@RTC17062.3.20252319».expected,
  readBack «CA:17062.5@RTC17062.5.199832215».site «CA:17062.5@RTC17062.5.199832215».input «CA:17062.5@RTC17062.5.199832215».expected,
  readBack «CA:17083@RTC17083.199998714».site «CA:17083@RTC17083.199998714».input «CA:17083@RTC17083.199998714».expected,
  readBack «CA:17131.5@RTC17131.5.20056917.6».site «CA:17131.5@RTC17131.5.20056917.6».input «CA:17131.5@RTC17131.5.20056917.6».expected,
  readBack «CA:17138.5@RTC17138.5.20227492».site «CA:17138.5@RTC17138.5.20227492».input «CA:17138.5@RTC17138.5.20227492».expected,
  readBack «CA:17138.6@RTC17138.6.20228412».site «CA:17138.6@RTC17138.6.20228412».input «CA:17138.6@RTC17138.6.20228412».expected,
  readBack «CA:17138.7@RTC17138.7.20251121».site «CA:17138.7@RTC17138.7.20251121».input «CA:17138.7@RTC17138.7.20251121».expected,
  readBack «CA:17138.8@RTC17138.8.20262611».site «CA:17138.8@RTC17138.8.20262611».input «CA:17138.8@RTC17138.8.20262611».expected,
  readBack «CA:17139.2@RTC17139.2.2023555».site «CA:17139.2@RTC17139.2.2023555».input «CA:17139.2@RTC17139.2.2023555».expected,
  readBack «CA:17139.3@RTC17139.3.2023556».site «CA:17139.3@RTC17139.3.2023556».input «CA:17139.3@RTC17139.3.2023556».expected,
  readBack «CA:17139.6@RTC17139.6.200569112».site «CA:17139.6@RTC17139.6.200569112».input «CA:17139.6@RTC17139.6.200569112».expected,
  readBack «CA:17149.1@RTC17149.1.202523122».site «CA:17149.1@RTC17149.1.202523122».input «CA:17149.1@RTC17149.1.202523122».expected,
  readBack «CA:17149.2@RTC17149.2.202523123».site «CA:17149.2@RTC17149.2.202523123».input «CA:17149.2@RTC17149.2.202523123».expected,
  readBack «CA:17156.1@RTC17156.1.20262368».site «CA:17156.1@RTC17156.1.20262368».input «CA:17156.1@RTC17156.1.20262368».expected,
  readBack «CA:17158.5@RTC17158.5.202523126».site «CA:17158.5@RTC17158.5.202523126».input «CA:17158.5@RTC17158.5.202523126».expected]

private def literals1 : List (Lean.Json × Lean.Json) := [
  readBack «CA:17201.4@RTC17201.4.200569119».site «CA:17201.4@RTC17201.4.200569119».input «CA:17201.4@RTC17201.4.200569119».expected,
  readBack «CA:17201.5@RTC17201.5.200569120».site «CA:17201.5@RTC17201.5.200569120».input «CA:17201.5@RTC17201.5.200569120».expected,
  readBack «CA:17201.6@RTC17201.6.202523129».site «CA:17201.6@RTC17201.6.202523129».input «CA:17201.6@RTC17201.6.202523129».expected,
  readBack «CA:17204.2@RTC17204.2.202523131».site «CA:17204.2@RTC17204.2.202523131».input «CA:17204.2@RTC17204.2.202523131».expected,
  readBack «CA:17204@RTC17204.202523130».site «CA:17204@RTC17204.202523130».input «CA:17204@RTC17204.202523130».expected,
  readBack «CA:17215.1@RTC17215.1.200569126.5».site «CA:17215.1@RTC17215.1.200569126.5».input «CA:17215.1@RTC17215.1.200569126.5».expected,
  readBack «CA:17215.4@RTC17215.4.200569126.6».site «CA:17215.4@RTC17215.4.200569126.6».input «CA:17215.4@RTC17215.4.200569126.6».expected,
  readBack «CA:17250.2@RTC17250.2.202523138».site «CA:17250.2@RTC17250.2.202523138».input «CA:17250.2@RTC17250.2.202523138».expected,
  readBack «CA:17256@RTC17256.200569132».site «CA:17256@RTC17256.200569132».input «CA:17256@RTC17256.200569132».expected,
  readBack «CA:17257.2@RTC17257.2.20101423».site «CA:17257.2@RTC17257.2.20101423».input «CA:17257.2@RTC17257.2.20101423».expected,
  readBack «CA:17257.4@RTC17257.4.20101424».site «CA:17257.4@RTC17257.4.20101424».input «CA:17257.4@RTC17257.4.20101424».expected,
  readBack «CA:17257@RTC17257.20101422».site «CA:17257@RTC17257.20101422».input «CA:17257@RTC17257.20101422».expected,
  readBack «CA:17275.2@RTC17275.2.20101425».site «CA:17275.2@RTC17275.2.20101425».input «CA:17275.2@RTC17275.2.20101425».expected,
  readBack «CA:17279.6@RTC17279.6.20101429».site «CA:17279.6@RTC17279.6.20101429».input «CA:17279.6@RTC17279.6.20101429».expected,
  readBack «CA:17322.5@RTC17322.5.202523147».site «CA:17322.5@RTC17322.5.202523147».input «CA:17322.5@RTC17322.5.202523147».expected,
  readBack «CA:17324@RTC17324.202523149».site «CA:17324@RTC17324.202523149».input «CA:17324@RTC17324.202523149».expected,
  readBack «CA:17553@RTC17553.199998740».site «CA:17553@RTC17553.199998740».input «CA:17553@RTC17553.199998740».expected,
  readBack «CA:17732@RTC17732.199998746».site «CA:17732@RTC17732.199998746».input «CA:17732@RTC17732.199998746».expected,
  readBack «CA:17734.6@RTC17734.6.200569137.6».site «CA:17734.6@RTC17734.6.200569137.6».input «CA:17734.6@RTC17734.6.200569137.6».expected,
  readBack «CA:17760@RTC17760.200569138».site «CA:17760@RTC17760.200569138».input «CA:17760@RTC17760.200569138».expected,
  readBack «CA:17856@RTC17856.200318514».site «CA:17856@RTC17856.200318514».input «CA:17856@RTC17856.200318514».expected,
  readBack «CA:17857@RTC17857.199998750».site «CA:17857@RTC17857.199998750».input «CA:17857@RTC17857.199998750».expected,
  readBack «CA:18038.4@RTC18038.4.199832240».site «CA:18038.4@RTC18038.4.199832240».input «CA:18038.4@RTC18038.4.199832240».expected,
  readBack «CA:18038@RTC18038.200318520».site «CA:18038@RTC18038.200318520».input «CA:18038@RTC18038.200318520».expected,
  readBack «CA:18045@RTC18045.202523161».site «CA:18045@RTC18045.202523161».input «CA:18045@RTC18045.202523161».expected,
  readBack «CA:18152@RTC18152.201892197».site «CA:18152@RTC18152.201892197».input «CA:18152@RTC18152.201892197».expected,
  readBack «CA:18415@RTC18415.20008624».site «CA:18415@RTC18415.20008624».input «CA:18415@RTC18415.20008624».expected,
  readBack «CA:19034@RTC19034.199993110».site «CA:19034@RTC19034.199993110».input «CA:19034@RTC19034.199993110».expected,
  readBack «CA:19035@RTC19035.201650108».site «CA:19035@RTC19035.201650108».input «CA:19035@RTC19035.201650108».expected,
  readBack «CA:19036@RTC19036.19933126».site «CA:19036@RTC19036.19933126».input «CA:19036@RTC19036.19933126».expected,
  readBack «CA:19043@RTC19043.20011912».site «CA:19043@RTC19043.20011912».input «CA:19043@RTC19043.20011912».expected,
  readBack «CA:19322@RTC19322.19933126».site «CA:19322@RTC19322.19933126».input «CA:19322@RTC19322.19933126».expected,
  readBack «CA:19372@RTC19372.19933126».site «CA:19372@RTC19372.19933126».input «CA:19372@RTC19372.19933126».expected,
  readBack «CA:19373@RTC19373.19933126».site «CA:19373@RTC19373.19933126».input «CA:19373@RTC19373.19933126».expected,
  readBack «CA:19392@RTC19392.199760537».site «CA:19392@RTC19392.199760537».input «CA:19392@RTC19392.199760537».expected,
  readBack «CA:19412@RTC19412.19933126».site «CA:19412@RTC19412.19933126».input «CA:19412@RTC19412.19933126».expected,
  readBack «CA:19413@RTC19413.19933126».site «CA:19413@RTC19413.19933126».input «CA:19413@RTC19413.19933126».expected,
  readBack «CA:19850@RTC19850.20076061».site «CA:19850@RTC19850.20076061».input «CA:19850@RTC19850.20076061».expected,
  readBack «CA:1@RTC1.1939154».site «CA:1@RTC1.1939154».input «CA:1@RTC1.1939154».expected,
  readBack «CA:20501@RTC20501.197843».site «CA:20501@RTC20501.197843».input «CA:20501@RTC20501.197843».expected,
  readBack «CA:20581@RTC20581.198415782».site «CA:20581@RTC20581.198415782».input «CA:20581@RTC20581.198415782».expected,
  readBack «CA:20625@RTC20625.197843».site «CA:20625@RTC20625.197843».input «CA:20625@RTC20625.197843».expected,
  readBack «CA:20639@RTC20639.201889615».site «CA:20639@RTC20639.201889615».input «CA:20639@RTC20639.201889615».expected,
  readBack «CA:20640@RTC20640.1978576».site «CA:20640@RTC20640.1978576».input «CA:20640@RTC20640.1978576».expected,
  readBack «CA:20800@RTC20800.20113693».site «CA:20800@RTC20800.20113693».input «CA:20800@RTC20800.20113693».expected,
  readBack «CA:21001@RTC21001.198815732».site «CA:21001@RTC21001.198815732».input «CA:21001@RTC21001.198815732».expected,
  readBack «CA:23001@RTC23001.200154322».site «CA:23001@RTC23001.200154322».input «CA:23001@RTC23001.200154322».expected,
  readBack «CA:23049.1@RTC23049.1.199111743».site «CA:23049.1@RTC23049.1.199111743».input «CA:23049.1@RTC23049.1.199111743».expected]

private def literals2 : List (Lean.Json × Lean.Json) := [
  readBack «CA:23049.2@RTC23049.2.199111744».site «CA:23049.2@RTC23049.2.199111744».input «CA:23049.2@RTC23049.2.199111744».expected,
  readBack «CA:23051.5@RTC23051.5.202623633».site «CA:23051.5@RTC23051.5.202623633».input «CA:23051.5@RTC23051.5.202623633».expected,
  readBack «CA:23058@RTC23058.200086244».site «CA:23058@RTC23058.200086244».input «CA:23058@RTC23058.200086244».expected,
  readBack «CA:23101.5@RTC23101.5.199387737.5».site «CA:23101.5@RTC23101.5.199387737.5».input «CA:23101.5@RTC23101.5.199387737.5».expected,
  readBack «CA:23101@RTC23101.20123».site «CA:23101@RTC23101.20123».input «CA:23101@RTC23101.20123».expected,
  readBack «CA:23102@RTC23102.195172».site «CA:23102@RTC23102.195172».input «CA:23102@RTC23102.195172».expected,
  readBack «CA:23104@RTC23104.200086245».site «CA:23104@RTC23104.200086245».input «CA:23104@RTC23104.200086245».expected,
  readBack «CA:23113@RTC23113.1949557».site «CA:23113@RTC23113.1949557».input «CA:23113@RTC23113.1949557».expected,
  readBack «CA:23114@RTC23114.20034557».site «CA:23114@RTC23114.20034557».input «CA:23114@RTC23114.20034557».expected,
  readBack «CA:23151.1@RTC23151.1.200086248».site «CA:23151.1@RTC23151.1.200086248».input «CA:23151.1@RTC23151.1.200086248».expected,
  readBack «CA:23151.2@RTC23151.2.200086249».site «CA:23151.2@RTC23151.2.200086249».input «CA:23151.2@RTC23151.2.200086249».expected,
  readBack «CA:23151@RTC23151.2015303484».site «CA:23151@RTC23151.2015303484».input «CA:23151@RTC23151.2015303484».expected,
  readBack «CA:23153@RTC23153.20194212».site «CA:23153@RTC23153.20194212».input «CA:23153@RTC23153.20194212».expected,
  readBack «CA:23154@RTC23154.199549817».site «CA:23154@RTC23154.199549817».input «CA:23154@RTC23154.199549817».expected,
  readBack «CA:23155@RTC23155.1977552».site «CA:23155@RTC23155.1977552».input «CA:23155@RTC23155.1977552».expected,
  readBack «CA:23181@RTC23181.200086251».site «CA:23181@RTC23181.200086251».input «CA:23181@RTC23181.200086251».expected,
  readBack «CA:23182@RTC23182.200154327».site «CA:23182@RTC23182.200154327».input «CA:23182@RTC23182.200154327».expected,
  readBack «CA:23183.1@RTC23183.1.200086253».site «CA:23183.1@RTC23183.1.200086253».input «CA:23183.1@RTC23183.1.200086253».expected,
  readBack «CA:23183.2@RTC23183.2.200086254».site «CA:23183.2@RTC23183.2.200086254».input «CA:23183.2@RTC23183.2.200086254».expected,
  readBack «CA:23183@RTC23183.200086252».site «CA:23183@RTC23183.200086252».input «CA:23183@RTC23183.200086252».expected,
  readBack «CA:23186@RTC23186.200086255».site «CA:23186@RTC23186.200086255».input «CA:23186@RTC23186.200086255».expected,
  readBack «CA:23187@RTC23187.1949557».site «CA:23187@RTC23187.1949557».input «CA:23187@RTC23187.1949557».expected,
  readBack «CA:23188@RTC23188.20004153».site «CA:23188@RTC23188.20004153».input «CA:23188@RTC23188.20004153».expected,
  readBack «CA:23224.5@RTC23224.5.1977552».site «CA:23224.5@RTC23224.5.1977552».input «CA:23224.5@RTC23224.5.1977552».expected,
  readBack «CA:23331@RTC23331.2022617131».site «CA:23331@RTC23331.2022617131».input «CA:23331@RTC23331.2022617131».expected,
  readBack «CA:23455.5@RTC23455.5.199832264».site «CA:23455.5@RTC23455.5.199832264».input «CA:23455.5@RTC23455.5.199832264».expected,
  readBack «CA:23456.5@RTC23456.5.202523182».site «CA:23456.5@RTC23456.5.202523182».input «CA:23456.5@RTC23456.5.202523182».expected,
  readBack «CA:23501@RTC23501.199760573».site «CA:23501@RTC23501.199760573».input «CA:23501@RTC23501.199760573».expected,
  readBack «CA:23503@RTC23503.1949557».site «CA:23503@RTC23503.1949557».input «CA:23503@RTC23503.1949557».expected,
  readBack «CA:23504@RTC23504.19711304».site «CA:23504@RTC23504.19711304».input «CA:23504@RTC23504.19711304».expected,
  readBack «CA:24308.10@RTC24308.10.20262612».site «CA:24308.10@RTC24308.10.20262612».input «CA:24308.10@RTC24308.10.20262612».expected,
  readBack «CA:24309.1@RTC24309.1.20228413».site «CA:24309.1@RTC24309.1.20228413».input «CA:24309.1@RTC24309.1.20228413».expected,
  readBack «CA:24309.2@RTC24309.2.20251122».site «CA:24309.2@RTC24309.2.20251122».input «CA:24309.2@RTC24309.2.20251122».expected,
  readBack «CA:24309.3@RTC24309.3.20227493».site «CA:24309.3@RTC24309.3.20227493».input «CA:24309.3@RTC24309.3.20227493».expected,
  readBack «CA:24309.6@RTC24309.6.20235513».site «CA:24309.6@RTC24309.6.20235513».input «CA:24309.6@RTC24309.6.20235513».expected,
  readBack «CA:24309.7@RTC24309.7.20235514».site «CA:24309.7@RTC24309.7.20235514».input «CA:24309.7@RTC24309.7.20235514».expected,
  readBack «CA:24327@RTC24327.199695248».site «CA:24327@RTC24327.199695248».input «CA:24327@RTC24327.199695248».expected,
  readBack «CA:24343.7@RTC24343.7.20023548».site «CA:24343.7@RTC24343.7.20023548».input «CA:24343.7@RTC24343.7.20023548».expected,
  readBack «CA:24355.5@RTC24355.5.202623635».site «CA:24355.5@RTC24355.5.202623635».input «CA:24355.5@RTC24355.5.202623635».expected,
  readBack «CA:24373@RTC24373.19891352111».site «CA:24373@RTC24373.19891352111».input «CA:24373@RTC24373.19891352111».expected,
  readBack «CA:24428@RTC24428.2025231100».site «CA:24428@RTC24428.2025231100».input «CA:24428@RTC24428.2025231100».expected,
  readBack «CA:24456@RTC24456.199111782».site «CA:24456@RTC24456.199111782».input «CA:24456@RTC24456.199111782».expected,
  readBack «CA:24457@RTC24457.2025231104».site «CA:24457@RTC24457.2025231104».input «CA:24457@RTC24457.2025231104».expected,
  readBack «CA:24471.5@RTC24471.5.2025231108».site «CA:24471.5@RTC24471.5.2025231108».input «CA:24471.5@RTC24471.5.2025231108».expected,
  readBack «CA:24661.6@RTC24661.6.2025231112».site «CA:24661.6@RTC24661.6.2025231112».input «CA:24661.6@RTC24661.6.2025231112».expected,
  readBack «CA:24691@RTC24691.19881178».site «CA:24691@RTC24691.19881178».input «CA:24691@RTC24691.19881178».expected,
  readBack «CA:24873@RTC24873.199269826».site «CA:24873@RTC24873.199269826».input «CA:24873@RTC24873.199269826».expected,
  readBack «CA:24954.1@RTC24954.1.1998322101».site «CA:24954.1@RTC24954.1.1998322101».input «CA:24954.1@RTC24954.1.1998322101».expected]

private def literals3 : List (Lean.Json × Lean.Json) := [
  readBack «CA:25139@RTC25139.19662».site «CA:25139@RTC25139.19662».input «CA:25139@RTC25139.19662».expected,
  readBack «CA:2605@RTC2605.19975464».site «CA:2605@RTC2605.19975464».input «CA:2605@RTC2605.19975464».expected,
  readBack «CA:2606@RTC2606.19975465».site «CA:2606@RTC2606.19975465».input «CA:2606@RTC2606.19975465».expected,
  readBack «CA:2610.5@RTC2610.5.199994123».site «CA:2610.5@RTC2610.5.199994123».input «CA:2610.5@RTC2610.5.199994123».expected,
  readBack «CA:2617@RTC2617.19915329».site «CA:2617@RTC2617.19915329».input «CA:2617@RTC2617.19915329».expected,
  readBack «CA:2618@RTC2618.199153210».site «CA:2618@RTC2618.199153210».input «CA:2618@RTC2618.199153210».expected,
  readBack «CA:2619@RTC2619.199470520».site «CA:2619@RTC2619.199470520».input «CA:2619@RTC2619.199470520».expected,
  readBack «CA:2700.1@RTC2700.1.19611926».site «CA:2700.1@RTC2700.1.19611926».input «CA:2700.1@RTC2700.1.19611926».expected,
  readBack «CA:2700@RTC2700.2006538611».site «CA:2700@RTC2700.2006538611».input «CA:2700@RTC2700.2006538611».expected,
  readBack «CA:2701@RTC2701.1949246».site «CA:2701@RTC2701.1949246».input «CA:2701@RTC2701.1949246».expected,
  readBack «CA:2702@RTC2702.1955384».site «CA:2702@RTC2702.1955384».input «CA:2702@RTC2702.1955384».expected,
  readBack «CA:2704@RTC2704.199153212».site «CA:2704@RTC2704.199153212».input «CA:2704@RTC2704.199153212».expected,
  readBack «CA:2705.5@RTC2705.5.199470521».site «CA:2705.5@RTC2705.5.199470521».input «CA:2705.5@RTC2705.5.199470521».expected,
  readBack «CA:2705@RTC2705.199153213».site «CA:2705@RTC2705.199153213».input «CA:2705@RTC2705.199153213».expected,
  readBack «CA:30001@RTC30001.19896341».site «CA:30001@RTC30001.19896341».input «CA:30001@RTC30001.19896341».expected,
  readBack «CA:30191@RTC30191.200092316».site «CA:30191@RTC30191.200092316».input «CA:30191@RTC30191.200092316».expected,
  readBack «CA:30204@RTC30204.19591040».site «CA:30204@RTC30204.19591040».input «CA:30204@RTC30204.19591040».expected,
  readBack «CA:30205@RTC30205.19591040».site «CA:30205@RTC30205.19591040».input «CA:30205@RTC30205.19591040».expected,
  readBack «CA:30206@RTC30206.202449934».site «CA:30206@RTC30206.202449934».input «CA:30206@RTC30206.202449934».expected,
  readBack «CA:30224@RTC30224.19591040».site «CA:30224@RTC30224.19591040».input «CA:30224@RTC30224.19591040».expected,
  readBack «CA:30225@RTC30225.202449938».site «CA:30225@RTC30225.202449938».input «CA:30225@RTC30225.202449938».expected,
  readBack «CA:30244@RTC30244.202449940».site «CA:30244@RTC30244.202449940».input «CA:30244@RTC30244.202449940».expected,
  readBack «CA:30261.5@RTC30261.5.1967881».site «CA:30261.5@RTC30261.5.1967881».input «CA:30261.5@RTC30261.5.1967881».expected,
  readBack «CA:30261@RTC30261.1982454169».site «CA:30261@RTC30261.1982454169».input «CA:30261@RTC30261.1982454169».expected,
  readBack «CA:30262@RTC30262.19591040».site «CA:30262@RTC30262.19591040».input «CA:30262@RTC30262.19591040».expected,
  readBack «CA:30263@RTC30263.202449941».site «CA:30263@RTC30263.202449941».input «CA:30263@RTC30263.202449941».expected,
  readBack «CA:30264@RTC30264.19591040».site «CA:30264@RTC30264.19591040».input «CA:30264@RTC30264.19591040».expected,
  readBack «CA:30265@RTC30265.202449942».site «CA:30265@RTC30265.202449942».input «CA:30265@RTC30265.202449942».expected,
  readBack «CA:30302@RTC30302.19741516».site «CA:30302@RTC30302.19741516».input «CA:30302@RTC30302.19741516».expected,
  readBack «CA:30353@RTC30353.199610037».site «CA:30353@RTC30353.199610037».input «CA:30353@RTC30353.199610037».expected,
  readBack «CA:30363@RTC30363.19591040».site «CA:30363@RTC30363.19591040».input «CA:30363@RTC30363.19591040».expected,
  readBack «CA:30367@RTC30367.19984206».site «CA:30367@RTC30367.19984206».input «CA:30367@RTC30367.19984206».expected,
  readBack «CA:30382@RTC30382.199860925».site «CA:30382@RTC30382.199860925».input «CA:30382@RTC30382.199860925».expected,
  readBack «CA:30383@RTC30383.199860926».site «CA:30383@RTC30383.199860926».input «CA:30383@RTC30383.199860926».expected,
  readBack «CA:30401@RTC30401.19591040».site «CA:30401@RTC30401.19591040».input «CA:30401@RTC30401.19591040».expected,
  readBack «CA:30407@RTC30407.19591040».site «CA:30407@RTC30407.19591040».input «CA:30407@RTC30407.19591040».expected,
  readBack «CA:30456@RTC30456.1974610».site «CA:30456@RTC30456.1974610».input «CA:30456@RTC30456.1974610».expected,
  readBack «CA:30457.1@RTC30457.1.201410512».site «CA:30457.1@RTC30457.1.201410512».input «CA:30457.1@RTC30457.1.201410512».expected,
  readBack «CA:30457.2@RTC30457.2.201410513».site «CA:30457.2@RTC30457.2.201410513».input «CA:30457.2@RTC30457.2.201410513».expected,
  readBack «CA:30457.3@RTC30457.3.201410514».site «CA:30457.3@RTC30457.3.201410514».input «CA:30457.3@RTC30457.3.201410514».expected,
  readBack «CA:30457.4@RTC30457.4.201410515».site «CA:30457.4@RTC30457.4.201410515».input «CA:30457.4@RTC30457.4.201410515».expected,
  readBack «CA:30457@RTC30457.201410511».site «CA:30457@RTC30457.201410511».input «CA:30457@RTC30457.201410511».expected,
  readBack «CA:31201@RTC31201.20175052».site «CA:31201@RTC31201.20175052».input «CA:31201@RTC31201.20175052».expected,
  readBack «CA:32001@RTC32001.19551842».site «CA:32001@RTC32001.19551842».input «CA:32001@RTC32001.19551842».expected,
  readBack «CA:32261@RTC32261.200092325».site «CA:32261@RTC32261.200092325».input «CA:32261@RTC32261.200092325».expected,
  readBack «CA:32301.5@RTC32301.5.1967881».site «CA:32301.5@RTC32301.5.1967881».input «CA:32301.5@RTC32301.5.1967881».expected,
  readBack «CA:32301@RTC32301.1982454174».site «CA:32301@RTC32301.1982454174».input «CA:32301@RTC32301.1982454174».expected,
  readBack «CA:32302@RTC32302.1967881».site «CA:32302@RTC32302.1967881».input «CA:32302@RTC32302.1967881».expected]

private def literals4 : List (Lean.Json × Lean.Json) := [
  readBack «CA:32304@RTC32304.1967881».site «CA:32304@RTC32304.1967881».input «CA:32304@RTC32304.1967881».expected,
  readBack «CA:32305@RTC32305.1967881».site «CA:32305@RTC32305.1967881».input «CA:32305@RTC32305.1967881».expected,
  readBack «CA:32388@RTC32388.199610038».site «CA:32388@RTC32388.199610038».input «CA:32388@RTC32388.199610038».expected,
  readBack «CA:32406@RTC32406.19984207».site «CA:32406@RTC32406.19984207».input «CA:32406@RTC32406.19984207».expected,
  readBack «CA:32411@RTC32411.19551842».site «CA:32411@RTC32411.19551842».input «CA:32411@RTC32411.19551842».expected,
  readBack «CA:32416@RTC32416.19551842».site «CA:32416@RTC32416.19551842».input «CA:32416@RTC32416.19551842».expected,
  readBack «CA:32418@RTC32418.19551842».site «CA:32418@RTC32418.19551842».input «CA:32418@RTC32418.19551842».expected,
  readBack «CA:32432@RTC32432.199860929».site «CA:32432@RTC32432.199860929».input «CA:32432@RTC32432.199860929».expected,
  readBack «CA:32433@RTC32433.199860930».site «CA:32433@RTC32433.199860930».input «CA:32433@RTC32433.199860930».expected,
  readBack «CA:32456@RTC32456.1974610».site «CA:32456@RTC32456.1974610».input «CA:32456@RTC32456.1974610».expected,
  readBack «CA:32458.1@RTC32458.1.201410517».site «CA:32458.1@RTC32458.1.201410517».input «CA:32458.1@RTC32458.1.201410517».expected,
  readBack «CA:32458.2@RTC32458.2.201410518».site «CA:32458.2@RTC32458.2.201410518».input «CA:32458.2@RTC32458.2.201410518».expected,
  readBack «CA:32458.3@RTC32458.3.201410519».site «CA:32458.3@RTC32458.3.201410519».input «CA:32458.3@RTC32458.3.201410519».expected,
  readBack «CA:32458.4@RTC32458.4.201410520».site «CA:32458.4@RTC32458.4.201410520».input «CA:32458.4@RTC32458.4.201410520».expected,
  readBack «CA:32458@RTC32458.201410516».site «CA:32458@RTC32458.201410516».input «CA:32458@RTC32458.201410516».expected,
  readBack «CA:38101@RTC38101.1976176».site «CA:38101@RTC38101.1976176».input «CA:38101@RTC38101.1976176».expected,
  readBack «CA:38414@RTC38414.1976176».site «CA:38414@RTC38414.1976176».input «CA:38414@RTC38414.1976176».expected,
  readBack «CA:38415@RTC38415.1976176».site «CA:38415@RTC38415.1976176».input «CA:38415@RTC38415.1976176».expected,
  readBack «CA:38416@RTC38416.202449955».site «CA:38416@RTC38416.202449955».input «CA:38416@RTC38416.202449955».expected,
  readBack «CA:38424@RTC38424.1976176».site «CA:38424@RTC38424.1976176».input «CA:38424@RTC38424.1976176».expected,
  readBack «CA:38425@RTC38425.202449959».site «CA:38425@RTC38425.202449959».input «CA:38425@RTC38425.202449959».expected,
  readBack «CA:38434@RTC38434.202449960».site «CA:38434@RTC38434.202449960».input «CA:38434@RTC38434.202449960».expected,
  readBack «CA:38441@RTC38441.1976176».site «CA:38441@RTC38441.1976176».input «CA:38441@RTC38441.1976176».expected,
  readBack «CA:38442@RTC38442.1976176».site «CA:38442@RTC38442.1976176».input «CA:38442@RTC38442.1976176».expected,
  readBack «CA:38443@RTC38443.1976176».site «CA:38443@RTC38443.1976176».input «CA:38443@RTC38443.1976176».expected,
  readBack «CA:38445@RTC38445.1976176».site «CA:38445@RTC38445.1976176».input «CA:38445@RTC38445.1976176».expected,
  readBack «CA:38446@RTC38446.1976176».site «CA:38446@RTC38446.1976176».input «CA:38446@RTC38446.1976176».expected,
  readBack «CA:38447@RTC38447.202449961».site «CA:38447@RTC38447.202449961».input «CA:38447@RTC38447.202449961».expected,
  readBack «CA:38512@RTC38512.1976176».site «CA:38512@RTC38512.1976176».input «CA:38512@RTC38512.1976176».expected,
  readBack «CA:38513@RTC38513.1976176».site «CA:38513@RTC38513.1976176».input «CA:38513@RTC38513.1976176».expected,
  readBack «CA:38576@RTC38576.199610039».site «CA:38576@RTC38576.199610039».input «CA:38576@RTC38576.199610039».expected,
  readBack «CA:38603@RTC38603.1976176».site «CA:38603@RTC38603.1976176».input «CA:38603@RTC38603.1976176».expected,
  readBack «CA:38607@RTC38607.1976176».site «CA:38607@RTC38607.1976176».input «CA:38607@RTC38607.1976176».expected,
  readBack «CA:38611@RTC38611.1976176».site «CA:38611@RTC38611.1976176».input «CA:38611@RTC38611.1976176».expected,
  readBack «CA:38615@RTC38615.1976176».site «CA:38615@RTC38615.1976176».input «CA:38615@RTC38615.1976176».expected,
  readBack «CA:38617@RTC38617.1976176».site «CA:38617@RTC38617.1976176».input «CA:38617@RTC38617.1976176».expected,
  readBack «CA:38622@RTC38622.1976176».site «CA:38622@RTC38622.1976176».input «CA:38622@RTC38622.1976176».expected,
  readBack «CA:38623@RTC38623.1976176».site «CA:38623@RTC38623.1976176».input «CA:38623@RTC38623.1976176».expected,
  readBack «CA:40001@RTC40001.1974991».site «CA:40001@RTC40001.1974991».input «CA:40001@RTC40001.1974991».expected,
  readBack «CA:40068@RTC40068.200092329».site «CA:40068@RTC40068.200092329».input «CA:40068@RTC40068.200092329».expected,
  readBack «CA:40074@RTC40074.1974991».site «CA:40074@RTC40074.1974991».input «CA:40074@RTC40074.1974991».expected,
  readBack «CA:40075@RTC40075.1974991».site «CA:40075@RTC40075.1974991».input «CA:40075@RTC40075.1974991».expected,
  readBack «CA:40076@RTC40076.202449965».site «CA:40076@RTC40076.202449965».input «CA:40076@RTC40076.202449965».expected,
  readBack «CA:40084@RTC40084.1974991».site «CA:40084@RTC40084.1974991».input «CA:40084@RTC40084.1974991».expected,
  readBack «CA:40085@RTC40085.202449969».site «CA:40085@RTC40085.202449969».input «CA:40085@RTC40085.202449969».expected,
  readBack «CA:40091@RTC40091.1974991».site «CA:40091@RTC40091.1974991».input «CA:40091@RTC40091.1974991».expected,
  readBack «CA:40092@RTC40092.1974991».site «CA:40092@RTC40092.1974991».input «CA:40092@RTC40092.1974991».expected,
  readBack «CA:40093@RTC40093.1974991».site «CA:40093@RTC40093.1974991».input «CA:40093@RTC40093.1974991».expected]

private def literals5 : List (Lean.Json × Lean.Json) := [
  readBack «CA:40095@RTC40095.1974991».site «CA:40095@RTC40095.1974991».input «CA:40095@RTC40095.1974991».expected,
  readBack «CA:40096@RTC40096.1993589163».site «CA:40096@RTC40096.1993589163».input «CA:40096@RTC40096.1993589163».expected,
  readBack «CA:40097@RTC40097.202449970».site «CA:40097@RTC40097.202449970».input «CA:40097@RTC40097.202449970».expected,
  readBack «CA:40113@RTC40113.1974991».site «CA:40113@RTC40113.1974991».input «CA:40113@RTC40113.1974991».expected,
  readBack «CA:40117@RTC40117.19984208».site «CA:40117@RTC40117.19984208».input «CA:40117@RTC40117.19984208».expected,
  readBack «CA:40125@RTC40125.1974991».site «CA:40125@RTC40125.1974991».input «CA:40125@RTC40125.1974991».expected,
  readBack «CA:40129@RTC40129.1974991».site «CA:40129@RTC40129.1974991».input «CA:40129@RTC40129.1974991».expected,
  readBack «CA:40131@RTC40131.1974991».site «CA:40131@RTC40131.1974991».input «CA:40131@RTC40131.1974991».expected,
  readBack «CA:40136@RTC40136.199860931».site «CA:40136@RTC40136.199860931».input «CA:40136@RTC40136.199860931».expected,
  readBack «CA:40137@RTC40137.199860931».site «CA:40137@RTC40137.199860931».input «CA:40137@RTC40137.199860931».expected,
  readBack «CA:40142@RTC40142.1974991».site «CA:40142@RTC40142.1974991».input «CA:40142@RTC40142.1974991».expected,
  readBack «CA:40143@RTC40143.1974991».site «CA:40143@RTC40143.1974991».input «CA:40143@RTC40143.1974991».expected,
  readBack «CA:40166@RTC40166.1996100310».site «CA:40166@RTC40166.1996100310».input «CA:40166@RTC40166.1996100310».expected,
  readBack «CA:40177.1@RTC40177.1.201410522».site «CA:40177.1@RTC40177.1.201410522».input «CA:40177.1@RTC40177.1.201410522».expected,
  readBack «CA:40177.2@RTC40177.2.201410523».site «CA:40177.2@RTC40177.2.201410523».input «CA:40177.2@RTC40177.2.201410523».expected,
  readBack «CA:40177.3@RTC40177.3.201410524».site «CA:40177.3@RTC40177.3.201410524».input «CA:40177.3@RTC40177.3.201410524».expected,
  readBack «CA:40177.4@RTC40177.4.201410525».site «CA:40177.4@RTC40177.4.201410525».input «CA:40177.4@RTC40177.4.201410525».expected,
  readBack «CA:40177@RTC40177.201410521».site «CA:40177@RTC40177.201410521».input «CA:40177@RTC40177.201410521».expected,
  readBack «CA:41001@RTC41001.1976443».site «CA:41001@RTC41001.1976443».input «CA:41001@RTC41001.1976443».expected,
  readBack «CA:41061@RTC41061.202143275».site «CA:41061@RTC41061.202143275».input «CA:41061@RTC41061.202143275».expected,
  readBack «CA:41073@RTC41073.202143280».site «CA:41073@RTC41073.202143280».input «CA:41073@RTC41073.202143280».expected,
  readBack «CA:41074@RTC41074.202143281».site «CA:41074@RTC41074.202143281».input «CA:41074@RTC41074.202143281».expected,
  readBack «CA:41075@RTC41075.202449971».site «CA:41075@RTC41075.202449971».input «CA:41075@RTC41075.202449971».expected,
  readBack «CA:41083@RTC41083.202143286».site «CA:41083@RTC41083.202143286».input «CA:41083@RTC41083.202143286».expected,
  readBack «CA:41084@RTC41084.202449975».site «CA:41084@RTC41084.202449975».input «CA:41084@RTC41084.202449975».expected,
  readBack «CA:41085@RTC41085.1976443».site «CA:41085@RTC41085.1976443».input «CA:41085@RTC41085.1976443».expected,
  readBack «CA:41086@RTC41086.202143288».site «CA:41086@RTC41086.202143288».input «CA:41086@RTC41086.202143288».expected,
  readBack «CA:41087@RTC41087.202143289».site «CA:41087@RTC41087.202143289».input «CA:41087@RTC41087.202143289».expected,
  readBack «CA:41089@RTC41089.202143291».site «CA:41089@RTC41089.202143291».input «CA:41089@RTC41089.202143291».expected,
  readBack «CA:41090@RTC41090.202143292».site «CA:41090@RTC41090.202143292».input «CA:41090@RTC41090.202143292».expected,
  readBack «CA:41091@RTC41091.202449976».site «CA:41091@RTC41091.202449976».input «CA:41091@RTC41091.202449976».expected,
  readBack «CA:41102@RTC41102.1976443».site «CA:41102@RTC41102.1976443».input «CA:41102@RTC41102.1976443».expected,
  readBack «CA:41106@RTC41106.2021432106».site «CA:41106@RTC41106.2021432106».input «CA:41106@RTC41106.2021432106».expected,
  readBack «CA:41108@RTC41108.1976443».site «CA:41108@RTC41108.1976443».input «CA:41108@RTC41108.1976443».expected,
  readBack «CA:41112@RTC41112.1976443».site «CA:41112@RTC41112.1976443».input «CA:41112@RTC41112.1976443».expected,
  readBack «CA:41114.2@RTC41114.2.199860933».site «CA:41114.2@RTC41114.2.199860933».input «CA:41114.2@RTC41114.2.199860933».expected,
  readBack «CA:41114.3@RTC41114.3.199860933».site «CA:41114.3@RTC41114.3.199860933».input «CA:41114.3@RTC41114.3.199860933».expected,
  readBack «CA:41114@RTC41114.2021432111».site «CA:41114@RTC41114.2021432111».input «CA:41114@RTC41114.2021432111».expected,
  readBack «CA:41116@RTC41116.1976443».site «CA:41116@RTC41116.1976443».input «CA:41116@RTC41116.1976443».expected,
  readBack «CA:41117@RTC41117.1982517373».site «CA:41117@RTC41117.1982517373».input «CA:41117@RTC41117.1982517373».expected,
  readBack «CA:41127.5@RTC41127.5.2021432124».site «CA:41127.5@RTC41127.5.2021432124».input «CA:41127.5@RTC41127.5.2021432124».expected,
  readBack «CA:41133.1@RTC41133.1.2021432131».site «CA:41133.1@RTC41133.1.2021432131».input «CA:41133.1@RTC41133.1.2021432131».expected,
  readBack «CA:41133.2@RTC41133.2.2021432132».site «CA:41133.2@RTC41133.2.2021432132».input «CA:41133.2@RTC41133.2.2021432132».expected,
  readBack «CA:41133.3@RTC41133.3.2021432133».site «CA:41133.3@RTC41133.3.2021432133».input «CA:41133.3@RTC41133.3.2021432133».expected,
  readBack «CA:41133.4@RTC41133.4.2021432134».site «CA:41133.4@RTC41133.4.2021432134».input «CA:41133.4@RTC41133.4.2021432134».expected,
  readBack «CA:41133@RTC41133.2021432130».site «CA:41133@RTC41133.2021432130».input «CA:41133@RTC41133.2021432130».expected,
  readBack «CA:43001@RTC43001.19817563».site «CA:43001@RTC43001.19817563».input «CA:43001@RTC43001.19817563».expected,
  readBack «CA:43171@RTC43171.200092345».site «CA:43171@RTC43171.200092345».input «CA:43171@RTC43171.200092345».expected]

private def literals6 : List (Lean.Json × Lean.Json) := [
  readBack «CA:43301@RTC43301.1984170712».site «CA:43301@RTC43301.1984170712».input «CA:43301@RTC43301.1984170712».expected,
  readBack «CA:43302@RTC43302.19817563».site «CA:43302@RTC43302.19817563».input «CA:43302@RTC43302.19817563».expected,
  readBack «CA:43303@RTC43303.1984170713».site «CA:43303@RTC43303.1984170713».input «CA:43303@RTC43303.1984170713».expected,
  readBack «CA:43305@RTC43305.19817563».site «CA:43305@RTC43305.19817563».input «CA:43305@RTC43305.19817563».expected,
  readBack «CA:43306@RTC43306.198249634».site «CA:43306@RTC43306.198249634».input «CA:43306@RTC43306.198249634».expected,
  readBack «CA:43307@RTC43307.202449984».site «CA:43307@RTC43307.202449984».input «CA:43307@RTC43307.202449984».expected,
  readBack «CA:43447@RTC43447.1996100312».site «CA:43447@RTC43447.1996100312».input «CA:43447@RTC43447.1996100312».expected,
  readBack «CA:43456@RTC43456.199842010».site «CA:43456@RTC43456.199842010».input «CA:43456@RTC43456.199842010».expected,
  readBack «CA:43471@RTC43471.19817563».site «CA:43471@RTC43471.19817563».input «CA:43471@RTC43471.19817563».expected,
  readBack «CA:43476@RTC43476.19817563».site «CA:43476@RTC43476.19817563».input «CA:43476@RTC43476.19817563».expected,
  readBack «CA:43478@RTC43478.198249640».site «CA:43478@RTC43478.198249640».input «CA:43478@RTC43478.198249640».expected,
  readBack «CA:43482@RTC43482.199860937».site «CA:43482@RTC43482.199860937».input «CA:43482@RTC43482.199860937».expected,
  readBack «CA:43483@RTC43483.199860938».site «CA:43483@RTC43483.199860938».input «CA:43483@RTC43483.199860938».expected,
  readBack «CA:43504@RTC43504.19817563».site «CA:43504@RTC43504.19817563».input «CA:43504@RTC43504.19817563».expected,
  readBack «CA:43507.1@RTC43507.1.201410532».site «CA:43507.1@RTC43507.1.201410532».input «CA:43507.1@RTC43507.1.201410532».expected,
  readBack «CA:43507.2@RTC43507.2.201410533».site «CA:43507.2@RTC43507.2.201410533».input «CA:43507.2@RTC43507.2.201410533».expected,
  readBack «CA:43507.3@RTC43507.3.201410534».site «CA:43507.3@RTC43507.3.201410534».input «CA:43507.3@RTC43507.3.201410534».expected,
  readBack «CA:43507.4@RTC43507.4.201410535».site «CA:43507.4@RTC43507.4.201410535».input «CA:43507.4@RTC43507.4.201410535».expected,
  readBack «CA:43507@RTC43507.201410531».site «CA:43507@RTC43507.201410531».input «CA:43507@RTC43507.201410531».expected,
  readBack «CA:43800@RTC43800.199412239».site «CA:43800@RTC43800.199412239».input «CA:43800@RTC43800.199412239».expected,
  readBack «CA:44000@RTC44000.200349128».site «CA:44000@RTC44000.200349128».input «CA:44000@RTC44000.200349128».expected,
  readBack «CA:45001@RTC45001.199365642».site «CA:45001@RTC45001.199365642».input «CA:45001@RTC45001.199365642».expected,
  readBack «CA:45161@RTC45161.200092352».site «CA:45161@RTC45161.200092352».input «CA:45161@RTC45161.200092352».expected,
  readBack «CA:45301@RTC45301.198713196».site «CA:45301@RTC45301.198713196».input «CA:45301@RTC45301.198713196».expected,
  readBack «CA:45302@RTC45302.198713196».site «CA:45302@RTC45302.198713196».input «CA:45302@RTC45302.198713196».expected,
  readBack «CA:45303@RTC45303.198713196».site «CA:45303@RTC45303.198713196».input «CA:45303@RTC45303.198713196».expected,
  readBack «CA:45305@RTC45305.198713196».site «CA:45305@RTC45305.198713196».input «CA:45305@RTC45305.198713196».expected,
  readBack «CA:45306@RTC45306.198713196».site «CA:45306@RTC45306.198713196».input «CA:45306@RTC45306.198713196».expected,
  readBack «CA:45307@RTC45307.202449992».site «CA:45307@RTC45307.202449992».input «CA:45307@RTC45307.202449992».expected,
  readBack «CA:45608@RTC45608.1996100313».site «CA:45608@RTC45608.1996100313».input «CA:45608@RTC45608.1996100313».expected,
  readBack «CA:45656@RTC45656.199842011».site «CA:45656@RTC45656.199842011».input «CA:45656@RTC45656.199842011».expected,
  readBack «CA:45701@RTC45701.198713196».site «CA:45701@RTC45701.198713196».input «CA:45701@RTC45701.198713196».expected,
  readBack «CA:45706@RTC45706.198713196».site «CA:45706@RTC45706.198713196».input «CA:45706@RTC45706.198713196».expected,
  readBack «CA:45708@RTC45708.198713196».site «CA:45708@RTC45708.198713196».input «CA:45708@RTC45708.198713196».expected,
  readBack «CA:45753@RTC45753.199860942».site «CA:45753@RTC45753.199860942».input «CA:45753@RTC45753.199860942».expected,
  readBack «CA:45754@RTC45754.2015303501».site «CA:45754@RTC45754.2015303501».input «CA:45754@RTC45754.2015303501».expected,
  readBack «CA:45854@RTC45854.198713196».site «CA:45854@RTC45854.198713196».input «CA:45854@RTC45854.198713196».expected,
  readBack «CA:45855.6.1@RTC45855.6.1.201410537».site «CA:45855.6.1@RTC45855.6.1.201410537».input «CA:45855.6.1@RTC45855.6.1.201410537».expected,
  readBack «CA:45855.6.2@RTC45855.6.2.201410538».site «CA:45855.6.2@RTC45855.6.2.201410538».input «CA:45855.6.2@RTC45855.6.2.201410538».expected,
  readBack «CA:45855.6.3@RTC45855.6.3.201410539».site «CA:45855.6.3@RTC45855.6.3.201410539».input «CA:45855.6.3@RTC45855.6.3.201410539».expected,
  readBack «CA:45855.6.4@RTC45855.6.4.201410540».site «CA:45855.6.4@RTC45855.6.4.201410540».input «CA:45855.6.4@RTC45855.6.4.201410540».expected,
  readBack «CA:45855.6@RTC45855.6.201410536».site «CA:45855.6@RTC45855.6.201410536».input «CA:45855.6@RTC45855.6.201410536».expected,
  readBack «CA:46001@RTC46001.19913006».site «CA:46001@RTC46001.19913006».input «CA:46001@RTC46001.19913006».expected,
  readBack «CA:46161@RTC46161.200092358».site «CA:46161@RTC46161.200092358».input «CA:46161@RTC46161.200092358».expected,
  readBack «CA:46202@RTC46202.202449996».site «CA:46202@RTC46202.202449996».input «CA:46202@RTC46202.202449996».expected,
  readBack «CA:46254@RTC46254.19913006».site «CA:46254@RTC46254.19913006».input «CA:46254@RTC46254.19913006».expected,
  readBack «CA:46255@RTC46255.2024499100».site «CA:46255@RTC46255.2024499100».input «CA:46255@RTC46255.2024499100».expected,
  readBack «CA:46351@RTC46351.19913006».site «CA:46351@RTC46351.19913006».input «CA:46351@RTC46351.19913006».expected]

private def literals7 : List (Lean.Json × Lean.Json) := [
  readBack «CA:46352@RTC46352.19913006».site «CA:46352@RTC46352.19913006».input «CA:46352@RTC46352.19913006».expected,
  readBack «CA:46353@RTC46353.19913006».site «CA:46353@RTC46353.19913006».input «CA:46353@RTC46353.19913006».expected,
  readBack «CA:46355@RTC46355.19913006».site «CA:46355@RTC46355.19913006».input «CA:46355@RTC46355.19913006».expected,
  readBack «CA:46356@RTC46356.19913006».site «CA:46356@RTC46356.19913006».input «CA:46356@RTC46356.19913006».expected,
  readBack «CA:46357@RTC46357.2024499102».site «CA:46357@RTC46357.2024499102».input «CA:46357@RTC46357.2024499102».expected,
  readBack «CA:46463@RTC46463.1996100314».site «CA:46463@RTC46463.1996100314».input «CA:46463@RTC46463.1996100314».expected,
  readBack «CA:46503@RTC46503.19913006».site «CA:46503@RTC46503.19913006».input «CA:46503@RTC46503.19913006».expected,
  readBack «CA:46507@RTC46507.199842012».site «CA:46507@RTC46507.199842012».input «CA:46507@RTC46507.199842012».expected,
  readBack «CA:46521@RTC46521.19913006».site «CA:46521@RTC46521.19913006».input «CA:46521@RTC46521.19913006».expected,
  readBack «CA:46526@RTC46526.19913006».site «CA:46526@RTC46526.19913006».input «CA:46526@RTC46526.19913006».expected,
  readBack «CA:46528@RTC46528.19913006».site «CA:46528@RTC46528.19913006».input «CA:46528@RTC46528.19913006».expected,
  readBack «CA:46542@RTC46542.199860945».site «CA:46542@RTC46542.199860945».input «CA:46542@RTC46542.199860945».expected,
  readBack «CA:46543@RTC46543.199860946».site «CA:46543@RTC46543.199860946».input «CA:46543@RTC46543.199860946».expected,
  readBack «CA:46605@RTC46605.19913006».site «CA:46605@RTC46605.19913006».input «CA:46605@RTC46605.19913006».expected,
  readBack «CA:46607.1@RTC46607.1.201410542».site «CA:46607.1@RTC46607.1.201410542».input «CA:46607.1@RTC46607.1.201410542».expected,
  readBack «CA:46607.2@RTC46607.2.201410543».site «CA:46607.2@RTC46607.2.201410543».input «CA:46607.2@RTC46607.2.201410543».expected,
  readBack «CA:46607.3@RTC46607.3.201410544».site «CA:46607.3@RTC46607.3.201410544».input «CA:46607.3@RTC46607.3.201410544».expected,
  readBack «CA:46607.4@RTC46607.4.201410545».site «CA:46607.4@RTC46607.4.201410545».input «CA:46607.4@RTC46607.4.201410545».expected,
  readBack «CA:46607@RTC46607.201410541».site «CA:46607@RTC46607.201410541».input «CA:46607@RTC46607.201410541».expected,
  readBack «CA:4807@RTC4807.199849725».site «CA:4807@RTC4807.199849725».input «CA:4807@RTC4807.199849725».expected,
  readBack «CA:50101@RTC50101.198914426».site «CA:50101@RTC50101.198914426».input «CA:50101@RTC50101.198914426».expected,
  readBack «CA:50112.8@RTC50112.8.200092365».site «CA:50112.8@RTC50112.8.200092365».input «CA:50112.8@RTC50112.8.200092365».expected,
  readBack «CA:50114@RTC50114.1990136654».site «CA:50114@RTC50114.1990136654».input «CA:50114@RTC50114.1990136654».expected,
  readBack «CA:50115@RTC50115.198914426».site «CA:50115@RTC50115.198914426».input «CA:50115@RTC50115.198914426».expected,
  readBack «CA:50116@RTC50116.198914426».site «CA:50116@RTC50116.198914426».input «CA:50116@RTC50116.198914426».expected,
  readBack «CA:50118@RTC50118.198914426».site «CA:50118@RTC50118.198914426».input «CA:50118@RTC50118.198914426».expected,
  readBack «CA:50119@RTC50119.1990136655».site «CA:50119@RTC50119.1990136655».input «CA:50119@RTC50119.1990136655».expected,
  readBack «CA:50120@RTC50120.2024499108».site «CA:50120@RTC50120.2024499108».input «CA:50120@RTC50120.2024499108».expected,
  readBack «CA:50138.5@RTC50138.5.1996100315».site «CA:50138.5@RTC50138.5.1996100315».input «CA:50138.5@RTC50138.5.1996100315».expected,
  readBack «CA:50142.2@RTC50142.2.199842013».site «CA:50142.2@RTC50142.2.199842013».input «CA:50142.2@RTC50142.2.199842013».expected,
  readBack «CA:50143@RTC50143.198914426».site «CA:50143@RTC50143.198914426».input «CA:50143@RTC50143.198914426».expected,
  readBack «CA:50148@RTC50148.198914426».site «CA:50148@RTC50148.198914426».input «CA:50148@RTC50148.198914426».expected,
  readBack «CA:50149@RTC50149.198914426».site «CA:50149@RTC50149.198914426».input «CA:50149@RTC50149.198914426».expected,
  readBack «CA:50150.1@RTC50150.1.199860949».site «CA:50150.1@RTC50150.1.199860949».input «CA:50150.1@RTC50150.1.199860949».expected,
  readBack «CA:50150.2@RTC50150.2.199860950».site «CA:50150.2@RTC50150.2.199860950».input «CA:50150.2@RTC50150.2.199860950».expected,
  readBack «CA:50155.6.1@RTC50155.6.1.201410547».site «CA:50155.6.1@RTC50155.6.1.201410547».input «CA:50155.6.1@RTC50155.6.1.201410547».expected,
  readBack «CA:50155.6.2@RTC50155.6.2.201410548».site «CA:50155.6.2@RTC50155.6.2.201410548».input «CA:50155.6.2@RTC50155.6.2.201410548».expected,
  readBack «CA:50155.6.3@RTC50155.6.3.201410549».site «CA:50155.6.3@RTC50155.6.3.201410549».input «CA:50155.6.3@RTC50155.6.3.201410549».expected,
  readBack «CA:50155.6.4@RTC50155.6.4.201410550».site «CA:50155.6.4@RTC50155.6.4.201410550».input «CA:50155.6.4@RTC50155.6.4.201410550».expected,
  readBack «CA:50155.6@RTC50155.6.201410546».site «CA:50155.6@RTC50155.6.201410546».input «CA:50155.6@RTC50155.6.201410546».expected,
  readBack «CA:50155@RTC50155.198914426».site «CA:50155@RTC50155.198914426».input «CA:50155@RTC50155.198914426».expected,
  readBack «CA:55001@RTC55001.20131772».site «CA:55001@RTC55001.20131772».input «CA:55001@RTC55001.20131772».expected,
  readBack «CA:55051@RTC55051.200092371».site «CA:55051@RTC55051.200092371».input «CA:55051@RTC55051.200092371».expected,
  readBack «CA:55081@RTC55081.19924071».site «CA:55081@RTC55081.19924071».input «CA:55081@RTC55081.19924071».expected,
  readBack «CA:55082@RTC55082.19924071».site «CA:55082@RTC55082.19924071».input «CA:55082@RTC55082.19924071».expected,
  readBack «CA:55083@RTC55083.19924071».site «CA:55083@RTC55083.19924071».input «CA:55083@RTC55083.19924071».expected,
  readBack «CA:55085@RTC55085.19924071».site «CA:55085@RTC55085.19924071».input «CA:55085@RTC55085.19924071».expected,
  readBack «CA:55086@RTC55086.19924071».site «CA:55086@RTC55086.19924071».input «CA:55086@RTC55086.19924071».expected]

private def literals8 : List (Lean.Json × Lean.Json) := [
  readBack «CA:55087@RTC55087.2024499115».site «CA:55087@RTC55087.2024499115».input «CA:55087@RTC55087.2024499115».expected,
  readBack «CA:55208@RTC55208.1996100316».site «CA:55208@RTC55208.1996100316».input «CA:55208@RTC55208.1996100316».expected,
  readBack «CA:55226@RTC55226.199842014».site «CA:55226@RTC55226.199842014».input «CA:55226@RTC55226.199842014».expected,
  readBack «CA:55246@RTC55246.19924071».site «CA:55246@RTC55246.19924071».input «CA:55246@RTC55246.19924071».expected,
  readBack «CA:55248@RTC55248.19924071».site «CA:55248@RTC55248.19924071».input «CA:55248@RTC55248.19924071».expected,
  readBack «CA:55262@RTC55262.199860953».site «CA:55262@RTC55262.199860953».input «CA:55262@RTC55262.199860953».expected,
  readBack «CA:55304@RTC55304.19924071».site «CA:55304@RTC55304.19924071».input «CA:55304@RTC55304.19924071».expected,
  readBack «CA:55306.1@RTC55306.1.201410552».site «CA:55306.1@RTC55306.1.201410552».input «CA:55306.1@RTC55306.1.201410552».expected,
  readBack «CA:55306.2@RTC55306.2.201410553».site «CA:55306.2@RTC55306.2.201410553».input «CA:55306.2@RTC55306.2.201410553».expected,
  readBack «CA:55306.3@RTC55306.3.201410554».site «CA:55306.3@RTC55306.3.201410554».input «CA:55306.3@RTC55306.3.201410554».expected,
  readBack «CA:55306.4@RTC55306.4.201410555».site «CA:55306.4@RTC55306.4.201410555».input «CA:55306.4@RTC55306.4.201410555».expected,
  readBack «CA:55306@RTC55306.201410551».site «CA:55306@RTC55306.201410551».input «CA:55306@RTC55306.201410551».expected,
  readBack «CA:5800@RTC5800.19917962».site «CA:5800@RTC5800.19917962».input «CA:5800@RTC5800.19917962».expected,
  readBack «CA:5900@RTC5900.199338710».site «CA:5900@RTC5900.199338710».input «CA:5900@RTC5900.199338710».expected,
  readBack «CA:60001@RTC60001.199491217».site «CA:60001@RTC60001.199491217».input «CA:60001@RTC60001.199491217».expected,
  readBack «CA:6001@RTC6001.194136».site «CA:6001@RTC6001.194136».input «CA:6001@RTC6001.194136».expected,
  readBack «CA:6005@RTC6005.1994120046».site «CA:6005@RTC6005.1994120046».input «CA:6005@RTC6005.1994120046».expected,
  readBack «CA:6006.1@RTC6006.1.19652».site «CA:6006.1@RTC6006.1.19652».input «CA:6006.1@RTC6006.1.19652».expected,
  readBack «CA:6006.3@RTC6006.3.19868251».site «CA:6006.3@RTC6006.3.19868251».input «CA:6006.3@RTC6006.3.19868251».expected,
  readBack «CA:6006.6@RTC6006.6.19571482».site «CA:6006.6@RTC6006.6.19571482».input «CA:6006.6@RTC6006.6.19571482».expected,
  readBack «CA:6006@RTC6006.19879153».site «CA:6006@RTC6006.19879153».input «CA:6006@RTC6006.19879153».expected,
  readBack «CA:6006@RTC6006.2026232».site «CA:6006@RTC6006.2026232».input «CA:6006@RTC6006.2026232».expected,
  readBack «CA:6007.5@RTC6007.5.1955795».site «CA:6007.5@RTC6007.5.1955795».input «CA:6007.5@RTC6007.5.1955795».expected,
  readBack «CA:6007@RTC6007.20154272».site «CA:6007@RTC6007.20154272».input «CA:6007@RTC6007.20154272».expected,
  readBack «CA:6008@RTC6008.194136».site «CA:6008@RTC6008.194136».input «CA:6008@RTC6008.194136».expected,
  readBack «CA:6009.1@RTC6009.1.19805461».site «CA:6009.1@RTC6009.1.19805461».input «CA:6009.1@RTC6009.1.19805461».expected,
  readBack «CA:6009.2@RTC6009.2.20154273».site «CA:6009.2@RTC6009.2.20154273».input «CA:6009.2@RTC6009.2.20154273».expected,
  readBack «CA:6009.5@RTC6009.5.2026234».site «CA:6009.5@RTC6009.5.2026234».input «CA:6009.5@RTC6009.5.2026234».expected,
  readBack «CA:6009@RTC6009.19652».site «CA:6009@RTC6009.19652».input «CA:6009@RTC6009.19652».expected,
  readBack «CA:6009@RTC6009.2026233».site «CA:6009@RTC6009.2026233».input «CA:6009@RTC6009.2026233».expected,
  readBack «CA:6010.1@RTC6010.1.19652».site «CA:6010.1@RTC6010.1.19652».input «CA:6010.1@RTC6010.1.19652».expected,
  readBack «CA:6010.5.1@RTC6010.5.1.2026237».site «CA:6010.5.1@RTC6010.5.1.2026237».input «CA:6010.5.1@RTC6010.5.1.2026237».expected,
  readBack «CA:6010.5@RTC6010.5.19651960».site «CA:6010.5@RTC6010.5.19651960».input «CA:6010.5@RTC6010.5.19651960».expected,
  readBack «CA:6010.5@RTC6010.5.2026236».site «CA:6010.5@RTC6010.5.2026236».input «CA:6010.5@RTC6010.5.2026236».expected,
  readBack «CA:6010.7@RTC6010.7.19781211».site «CA:6010.7@RTC6010.7.19781211».input «CA:6010.7@RTC6010.7.19781211».expected,
  readBack «CA:6010.9@RTC6010.9.2026238».site «CA:6010.9@RTC6010.9.2026238».input «CA:6010.9@RTC6010.9.2026238».expected,
  readBack «CA:6010@RTC6010.19879154».site «CA:6010@RTC6010.19879154».input «CA:6010@RTC6010.19879154».expected,
  readBack «CA:6010@RTC6010.2026235».site «CA:6010@RTC6010.2026235».input «CA:6010@RTC6010.2026235».expected,
  readBack «CA:6013@RTC6013.194136».site «CA:6013@RTC6013.194136».input «CA:6013@RTC6013.194136».expected,
  readBack «CA:6014@RTC6014.19831841».site «CA:6014@RTC6014.19831841».input «CA:6014@RTC6014.19831841».expected,
  readBack «CA:6015@RTC6015.1991851».site «CA:6015@RTC6015.1991851».input «CA:6015@RTC6015.1991851».expected,
  readBack «CA:6016.1@RTC6016.1.20262310».site «CA:6016.1@RTC6016.1.20262310».input «CA:6016.1@RTC6016.1.20262310».expected,
  readBack «CA:6016.2@RTC6016.2.20262311».site «CA:6016.2@RTC6016.2.20262311».input «CA:6016.2@RTC6016.2.20262311».expected,
  readBack «CA:6016.3@RTC6016.3.19711777».site «CA:6016.3@RTC6016.3.19711777».input «CA:6016.3@RTC6016.3.19711777».expected,
  readBack «CA:6016.5@RTC6016.5.19651960».site «CA:6016.5@RTC6016.5.19651960».input «CA:6016.5@RTC6016.5.19651960».expected,
  readBack «CA:6016@RTC6016.194136».site «CA:6016@RTC6016.194136».input «CA:6016@RTC6016.194136».expected,
  readBack «CA:6016@RTC6016.2026239».site «CA:6016@RTC6016.2026239».input «CA:6016@RTC6016.2026239».expected,
  readBack «CA:60173@RTC60173.199491217».site «CA:60173@RTC60173.199491217».input «CA:60173@RTC60173.199491217».expected]

private def literals9 : List (Lean.Json × Lean.Json) := [
  readBack «CA:6017@RTC6017.194136».site «CA:6017@RTC6017.194136».input «CA:6017@RTC6017.194136».expected,
  readBack «CA:6019@RTC6019.1951870».site «CA:6019@RTC6019.1951870».input «CA:6019@RTC6019.1951870».expected,
  readBack «CA:6023@RTC6023.19711777».site «CA:6023@RTC6023.19711777».input «CA:6023@RTC6023.19711777».expected,
  readBack «CA:6024@RTC6024.19711777».site «CA:6024@RTC6024.19711777».input «CA:6024@RTC6024.19711777».expected,
  readBack «CA:60251@RTC60251.200092376».site «CA:60251@RTC60251.200092376».input «CA:60251@RTC60251.200092376».expected,
  readBack «CA:6025@RTC6025.20037021».site «CA:6025@RTC6025.20037021».input «CA:6025@RTC6025.20037021».expected,
  readBack «CA:60303@RTC60303.199491217».site «CA:60303@RTC60303.199491217».input «CA:60303@RTC60303.199491217».expected,
  readBack «CA:60304@RTC60304.199491217».site «CA:60304@RTC60304.199491217».input «CA:60304@RTC60304.199491217».expected,
  readBack «CA:60311@RTC60311.2024499119».site «CA:60311@RTC60311.2024499119».input «CA:60311@RTC60311.2024499119».expected,
  readBack «CA:60312@RTC60312.199491217».site «CA:60312@RTC60312.199491217».input «CA:60312@RTC60312.199491217».expected,
  readBack «CA:60313@RTC60313.199491217».site «CA:60313@RTC60313.199491217».input «CA:60313@RTC60313.199491217».expected,
  readBack «CA:60340@RTC60340.2024499123».site «CA:60340@RTC60340.2024499123».input «CA:60340@RTC60340.2024499123».expected,
  readBack «CA:60350@RTC60350.199491217».site «CA:60350@RTC60350.199491217».input «CA:60350@RTC60350.199491217».expected,
  readBack «CA:60351@RTC60351.199491217».site «CA:60351@RTC60351.199491217».input «CA:60351@RTC60351.199491217».expected,
  readBack «CA:60352@RTC60352.199491217».site «CA:60352@RTC60352.199491217».input «CA:60352@RTC60352.199491217».expected,
  readBack «CA:60354@RTC60354.199491217».site «CA:60354@RTC60354.199491217».input «CA:60354@RTC60354.199491217».expected,
  readBack «CA:60355@RTC60355.199491217».site «CA:60355@RTC60355.199491217».input «CA:60355@RTC60355.199491217».expected,
  readBack «CA:6040@RTC6040.201952».site «CA:6040@RTC6040.201952».input «CA:6040@RTC6040.201952».expected,
  readBack «CA:60422@RTC60422.199491217».site «CA:60422@RTC60422.199491217».input «CA:60422@RTC60422.199491217».expected,
  readBack «CA:60492@RTC60492.1996100317».site «CA:60492@RTC60492.1996100317».input «CA:60492@RTC60492.1996100317».expected,
  readBack «CA:6051.5@RTC6051.5.200324.12».site «CA:6051.5@RTC6051.5.200324.12».input «CA:6051.5@RTC6051.5.200324.12».expected,
  readBack «CA:6051.6@RTC6051.6.2003134».site «CA:6051.6@RTC6051.6.2003134».input «CA:6051.6@RTC6051.6.2003134».expected,
  readBack «CA:60523@RTC60523.199491217».site «CA:60523@RTC60523.199491217».input «CA:60523@RTC60523.199491217».expected,
  readBack «CA:60525@RTC60525.199842015».site «CA:60525@RTC60525.199842015».input «CA:60525@RTC60525.199842015».expected,
  readBack «CA:6052@RTC6052.20262312».site «CA:6052@RTC6052.20262312».input «CA:6052@RTC6052.20262312».expected,
  readBack «CA:60541@RTC60541.199491217».site «CA:60541@RTC60541.199491217».input «CA:60541@RTC60541.199491217».expected,
  readBack «CA:60546@RTC60546.199491217».site «CA:60546@RTC60546.199491217».input «CA:60546@RTC60546.199491217».expected,
  readBack «CA:60548@RTC60548.199491217».site «CA:60548@RTC60548.199491217».input «CA:60548@RTC60548.199491217».expected,
  readBack «CA:6054@RTC6054.20262313».site «CA:6054@RTC6054.20262313».input «CA:6054@RTC6054.20262313».expected,
  readBack «CA:6055@RTC6055.20243410».site «CA:6055@RTC6055.20243410».input «CA:6055@RTC6055.20243410».expected,
  readBack «CA:60562@RTC60562.199860958».site «CA:60562@RTC60562.199860958».input «CA:60562@RTC60562.199860958».expected,
  readBack «CA:60563@RTC60563.199860959».site «CA:60563@RTC60563.199860959».input «CA:60563@RTC60563.199860959».expected,
  readBack «CA:60610@RTC60610.199491217».site «CA:60610@RTC60610.199491217».input «CA:60610@RTC60610.199491217».expected,
  readBack «CA:60611.1@RTC60611.1.201410557».site «CA:60611.1@RTC60611.1.201410557».input «CA:60611.1@RTC60611.1.201410557».expected,
  readBack «CA:60611.2@RTC60611.2.201410558».site «CA:60611.2@RTC60611.2.201410558».input «CA:60611.2@RTC60611.2.201410558».expected,
  readBack «CA:60611.3@RTC60611.3.201410559».site «CA:60611.3@RTC60611.3.201410559».input «CA:60611.3@RTC60611.3.201410559».expected,
  readBack «CA:60611.4@RTC60611.4.201410560».site «CA:60611.4@RTC60611.4.201410560».input «CA:60611.4@RTC60611.4.201410560».expected,
  readBack «CA:60611@RTC60611.201410556».site «CA:60611@RTC60611.201410556».input «CA:60611@RTC60611.201410556».expected,
  readBack «CA:6201.55@RTC6201.55.20262314».site «CA:6201.55@RTC6201.55.20262314».input «CA:6201.55@RTC6201.55.20262314».expected,
  readBack «CA:6201.5@RTC6201.5.200324.14».site «CA:6201.5@RTC6201.5.200324.14».input «CA:6201.5@RTC6201.5.200324.14».expected,
  readBack «CA:6201.6@RTC6201.6.2003136».site «CA:6201.6@RTC6201.6.2003136».input «CA:6201.6@RTC6201.6.2003136».expected,
  readBack «CA:6201.7@RTC6201.7.2009183».site «CA:6201.7@RTC6201.7.2009183».input «CA:6201.7@RTC6201.7.2009183».expected,
  readBack «CA:6203.5@RTC6203.5.20243412».site «CA:6203.5@RTC6203.5.20243412».input «CA:6203.5@RTC6203.5.20243412».expected,
  readBack «CA:6362.4@RTC6362.4.20262315».site «CA:6362.4@RTC6362.4.20262315».input «CA:6362.4@RTC6362.4.20262315».expected,
  readBack «CA:6372.1@RTC6372.1.20262317».site «CA:6372.1@RTC6372.1.20262317».input «CA:6372.1@RTC6372.1.20262317».expected,
  readBack «CA:6372@RTC6372.20262316».site «CA:6372@RTC6372.20262316».input «CA:6372@RTC6372.20262316».expected,
  readBack «CA:6406@RTC6406.20262318».site «CA:6406@RTC6406.20262318».input «CA:6406@RTC6406.20262318».expected,
  readBack «CA:6479.4@RTC6479.4.19914734».site «CA:6479.4@RTC6479.4.19914734».input «CA:6479.4@RTC6479.4.19914734».expected]

private def literals10 : List (Lean.Json × Lean.Json) := [
  readBack «CA:6484@RTC6484.194136».site «CA:6484@RTC6484.194136».input «CA:6484@RTC6484.194136».expected,
  readBack «CA:6485@RTC6485.194136».site «CA:6485@RTC6485.194136».input «CA:6485@RTC6485.194136».expected,
  readBack «CA:6486@RTC6486.20244992».site «CA:6486@RTC6486.20244992».input «CA:6486@RTC6486.20244992».expected,
  readBack «CA:6514@RTC6514.1941247».site «CA:6514@RTC6514.1941247».input «CA:6514@RTC6514.1941247».expected,
  readBack «CA:6515@RTC6515.202449910».site «CA:6515@RTC6515.202449910».input «CA:6515@RTC6515.202449910».expected,
  readBack «CA:6539@RTC6539.202449911».site «CA:6539@RTC6539.202449911».input «CA:6539@RTC6539.202449911».expected,
  readBack «CA:6561.5@RTC6561.5.1967881».site «CA:6561.5@RTC6561.5.1967881».input «CA:6561.5@RTC6561.5.1967881».expected,
  readBack «CA:6561@RTC6561.1982454149».site «CA:6561@RTC6561.1982454149».input «CA:6561@RTC6561.1982454149».expected,
  readBack «CA:6562@RTC6562.194136».site «CA:6562@RTC6562.194136».input «CA:6562@RTC6562.194136».expected,
  readBack «CA:6564@RTC6564.194136».site «CA:6564@RTC6564.194136».input «CA:6564@RTC6564.194136».expected,
  readBack «CA:6565@RTC6565.194136».site «CA:6565@RTC6565.194136».input «CA:6565@RTC6565.194136».expected,
  readBack «CA:6566@RTC6566.202449912».site «CA:6566@RTC6566.202449912».input «CA:6566@RTC6566.202449912».expected,
  readBack «CA:6712@RTC6712.194136».site «CA:6712@RTC6712.194136».input «CA:6712@RTC6712.194136».expected,
  readBack «CA:6713@RTC6713.19741516».site «CA:6713@RTC6713.19741516».input «CA:6713@RTC6713.19741516».expected,
  readBack «CA:6831@RTC6831.199610034.5».site «CA:6831@RTC6831.199610034.5».input «CA:6831@RTC6831.199610034.5».expected,
  readBack «CA:6904@RTC6904.1987385».site «CA:6904@RTC6904.1987385».input «CA:6904@RTC6904.1987385».expected,
  readBack «CA:6908@RTC6908.1968540».site «CA:6908@RTC6908.1968540».input «CA:6908@RTC6908.1968540».expected,
  readBack «CA:6931@RTC6931.194136».site «CA:6931@RTC6931.194136».input «CA:6931@RTC6931.194136».expected,
  readBack «CA:6935@RTC6935.1945926».site «CA:6935@RTC6935.1945926».input «CA:6935@RTC6935.1945926».expected,
  readBack «CA:6937@RTC6937.194136».site «CA:6937@RTC6937.194136».input «CA:6937@RTC6937.194136».expected,
  readBack «CA:6962@RTC6962.194136».site «CA:6962@RTC6962.194136».input «CA:6962@RTC6962.194136».expected,
  readBack «CA:6963@RTC6963.194136».site «CA:6963@RTC6963.194136».input «CA:6963@RTC6963.194136».expected,
  readBack «CA:7051.3@RTC7051.3.20262319».site «CA:7051.3@RTC7051.3.20262319».input «CA:7051.3@RTC7051.3.20262319».expected,
  readBack «CA:7058@RTC7058.1974610».site «CA:7058@RTC7058.1974610».input «CA:7058@RTC7058.1974610».expected,
  readBack «CA:7076.1@RTC7076.1.2003871».site «CA:7076.1@RTC7076.1.2003871».input «CA:7076.1@RTC7076.1.2003871».expected,
  readBack «CA:7076.2@RTC7076.2.2003871».site «CA:7076.2@RTC7076.2.2003871».input «CA:7076.2@RTC7076.2.2003871».expected,
  readBack «CA:7076.3@RTC7076.3.2003871».site «CA:7076.3@RTC7076.3.2003871».input «CA:7076.3@RTC7076.3.2003871».expected,
  readBack «CA:7076.4@RTC7076.4.2003871».site «CA:7076.4@RTC7076.4.2003871».input «CA:7076.4@RTC7076.4.2003871».expected,
  readBack «CA:7076@RTC7076.2003871».site «CA:7076@RTC7076.2003871».input «CA:7076@RTC7076.2003871».expected,
  readBack «CA:7080@RTC7080.198815741».site «CA:7080@RTC7080.198815741».input «CA:7080@RTC7080.198815741».expected,
  readBack «CA:7200@RTC7200.19551311».site «CA:7200@RTC7200.19551311».input «CA:7200@RTC7200.19551311».expected,
  readBack «CA:7202.1@RTC7202.1.20262320».site «CA:7202.1@RTC7202.1.20262320».input «CA:7202.1@RTC7202.1.20262320».expected,
  readBack «CA:7221@RTC7221.19977024».site «CA:7221@RTC7221.19977024».input «CA:7221@RTC7221.19977024».expected,
  readBack «CA:7251@RTC7251.196924».site «CA:7251@RTC7251.196924».input «CA:7251@RTC7251.196924».expected,
  readBack «CA:7254@RTC7254.20262321».site «CA:7254@RTC7254.20262321».input «CA:7254@RTC7254.20262321».expected,
  readBack «CA:7284.8@RTC7284.8.2018611».site «CA:7284.8@RTC7284.8.2018611».input «CA:7284.8@RTC7284.8.2018611».expected,
  readBack «CA:7301@RTC7301.200010532».site «CA:7301@RTC7301.200010532».input «CA:7301@RTC7301.200010532».expected,
  readBack «CA:741@RTC741.1976877».site «CA:741@RTC741.1976877».input «CA:741@RTC741.1976877».expected,
  readBack «CA:747@RTC747.1976877».site «CA:747@RTC747.1976877».input «CA:747@RTC747.1976877».expected,
  readBack «CA:7493@RTC7493.2000105310».site «CA:7493@RTC7493.2000105310».input «CA:7493@RTC7493.2000105310».expected,
  readBack «CA:7659.91@RTC7659.91.200125113».site «CA:7659.91@RTC7659.91.200125113».input «CA:7659.91@RTC7659.91.200125113».expected,
  readBack «CA:7662@RTC7662.2000105312».site «CA:7662@RTC7662.2000105312».input «CA:7662@RTC7662.2000105312».expected,
  readBack «CA:7663@RTC7663.2000105312».site «CA:7663@RTC7663.2000105312».input «CA:7663@RTC7663.2000105312».expected,
  readBack «CA:7671@RTC7671.202449917».site «CA:7671@RTC7671.202449917».input «CA:7671@RTC7671.202449917».expected,
  readBack «CA:7672@RTC7672.2000105312».site «CA:7672@RTC7672.2000105312».input «CA:7672@RTC7672.2000105312».expected,
  readBack «CA:7673@RTC7673.2000105312».site «CA:7673@RTC7673.2000105312».input «CA:7673@RTC7673.2000105312».expected,
  readBack «CA:7707@RTC7707.2000105312».site «CA:7707@RTC7707.2000105312».input «CA:7707@RTC7707.2000105312».expected,
  readBack «CA:7710.5@RTC7710.5.2000105312».site «CA:7710.5@RTC7710.5.2000105312».input «CA:7710.5@RTC7710.5.2000105312».expected]

private def literals11 : List (Lean.Json × Lean.Json) := [
  readBack «CA:7710@RTC7710.2000105312».site «CA:7710@RTC7710.2000105312».input «CA:7710@RTC7710.2000105312».expected,
  readBack «CA:7711@RTC7711.2000105312».site «CA:7711@RTC7711.2000105312».input «CA:7711@RTC7711.2000105312».expected,
  readBack «CA:7712@RTC7712.2000105312».site «CA:7712@RTC7712.2000105312».input «CA:7712@RTC7712.2000105312».expected,
  readBack «CA:7713@RTC7713.2000105312».site «CA:7713@RTC7713.2000105312».input «CA:7713@RTC7713.2000105312».expected,
  readBack «CA:7864@RTC7864.19741516».site «CA:7864@RTC7864.19741516».input «CA:7864@RTC7864.19741516».expected,
  readBack «CA:7983@RTC7983.199860913».site «CA:7983@RTC7983.199860913».input «CA:7983@RTC7983.199860913».expected,
  readBack «CA:8129@RTC8129.194137».site «CA:8129@RTC8129.194137».input «CA:8129@RTC8129.194137».expected,
  readBack «CA:8131@RTC8131.19984202».site «CA:8131@RTC8131.19984202».input «CA:8131@RTC8131.19984202».expected,
  readBack «CA:8146@RTC8146.2000105336».site «CA:8146@RTC8146.2000105336».input «CA:8146@RTC8146.2000105336».expected,
  readBack «CA:8150@RTC8150.2000105337».site «CA:8150@RTC8150.2000105337».input «CA:8150@RTC8150.2000105337».expected,
  readBack «CA:8152@RTC8152.2000105338».site «CA:8152@RTC8152.2000105338».input «CA:8152@RTC8152.2000105338».expected,
  readBack «CA:8172@RTC8172.199860915».site «CA:8172@RTC8172.199860915».input «CA:8172@RTC8172.199860915».expected,
  readBack «CA:8173@RTC8173.199860916».site «CA:8173@RTC8173.199860916».input «CA:8173@RTC8173.199860916».expected,
  readBack «CA:8256@RTC8256.1974610».site «CA:8256@RTC8256.1974610».input «CA:8256@RTC8256.1974610».expected,
  readBack «CA:8258.1@RTC8258.1.20141052».site «CA:8258.1@RTC8258.1.20141052».input «CA:8258.1@RTC8258.1.20141052».expected,
  readBack «CA:8258.2@RTC8258.2.20141053».site «CA:8258.2@RTC8258.2.20141053».input «CA:8258.2@RTC8258.2.20141053».expected,
  readBack «CA:8258.3@RTC8258.3.20141054».site «CA:8258.3@RTC8258.3.20141054».input «CA:8258.3@RTC8258.3.20141054».expected,
  readBack «CA:8258.4@RTC8258.4.20141055».site «CA:8258.4@RTC8258.4.20141055».input «CA:8258.4@RTC8258.4.20141055».expected,
  readBack «CA:8258@RTC8258.20141051».site «CA:8258@RTC8258.20141051».input «CA:8258@RTC8258.20141051».expected,
  readBack «CA:8601@RTC8601.194138».site «CA:8601@RTC8601.194138».input «CA:8601@RTC8601.194138».expected,
  readBack «CA:8761@RTC8761.200092311».site «CA:8761@RTC8761.200092311».input «CA:8761@RTC8761.200092311».expected,
  readBack «CA:8779@RTC8779.19572129».site «CA:8779@RTC8779.19572129».input «CA:8779@RTC8779.19572129».expected,
  readBack «CA:8780@RTC8780.19572129».site «CA:8780@RTC8780.19572129».input «CA:8780@RTC8780.19572129».expected,
  readBack «CA:8781@RTC8781.202449922».site «CA:8781@RTC8781.202449922».input «CA:8781@RTC8781.202449922».expected,
  readBack «CA:8804@RTC8804.1963556».site «CA:8804@RTC8804.1963556».input «CA:8804@RTC8804.1963556».expected,
  readBack «CA:8805@RTC8805.202449926».site «CA:8805@RTC8805.202449926».input «CA:8805@RTC8805.202449926».expected,
  readBack «CA:8829@RTC8829.202449927».site «CA:8829@RTC8829.202449927».input «CA:8829@RTC8829.202449927».expected,
  readBack «CA:8851.5@RTC8851.5.1967881».site «CA:8851.5@RTC8851.5.1967881».input «CA:8851.5@RTC8851.5.1967881».expected,
  readBack «CA:8851@RTC8851.1984193115».site «CA:8851@RTC8851.1984193115».input «CA:8851@RTC8851.1984193115».expected,
  readBack «CA:8852@RTC8852.19572129».site «CA:8852@RTC8852.19572129».input «CA:8852@RTC8852.19572129».expected,
  readBack «CA:8853@RTC8853.202449928».site «CA:8853@RTC8853.202449928».input «CA:8853@RTC8853.202449928».expected,
  readBack «CA:8854@RTC8854.19547».site «CA:8854@RTC8854.19547».input «CA:8854@RTC8854.19547».expected,
  readBack «CA:8855@RTC8855.202449929».site «CA:8855@RTC8855.202449929».input «CA:8855@RTC8855.202449929».expected,
  readBack «CA:8972@RTC8972.19741516».site «CA:8972@RTC8972.19741516».input «CA:8972@RTC8972.19741516».expected,
  readBack «CA:9032@RTC9032.199610035».site «CA:9032@RTC9032.199610035».input «CA:9032@RTC9032.199610035».expected,
  readBack «CA:9153@RTC9153.194138».site «CA:9153@RTC9153.194138».input «CA:9153@RTC9153.194138».expected,
  readBack «CA:9156@RTC9156.19984203».site «CA:9156@RTC9156.19984203».input «CA:9156@RTC9156.19984203».expected,
  readBack «CA:9171@RTC9171.1941870».site «CA:9171@RTC9171.1941870».input «CA:9171@RTC9171.1941870».expected,
  readBack «CA:9175@RTC9175.194138».site «CA:9175@RTC9175.194138».input «CA:9175@RTC9175.194138».expected,
  readBack «CA:9182@RTC9182.199860920».site «CA:9182@RTC9182.199860920».input «CA:9182@RTC9182.199860920».expected,
  readBack «CA:9183@RTC9183.199860921».site «CA:9183@RTC9183.199860921».input «CA:9183@RTC9183.199860921».expected,
  readBack «CA:9257@RTC9257.1974610».site «CA:9257@RTC9257.1974610».input «CA:9257@RTC9257.1974610».expected,
  readBack «CA:9259.1@RTC9259.1.20141057».site «CA:9259.1@RTC9259.1.20141057».input «CA:9259.1@RTC9259.1.20141057».expected,
  readBack «CA:9259.2@RTC9259.2.20141058».site «CA:9259.2@RTC9259.2.20141058».input «CA:9259.2@RTC9259.2.20141058».expected,
  readBack «CA:9259.3@RTC9259.3.20141059».site «CA:9259.3@RTC9259.3.20141059».input «CA:9259.3@RTC9259.3.20141059».expected,
  readBack «CA:9259.4@RTC9259.4.201410510».site «CA:9259.4@RTC9259.4.201410510».input «CA:9259.4@RTC9259.4.201410510».expected,
  readBack «CA:9259@RTC9259.20141056».site «CA:9259@RTC9259.20141056».input «CA:9259@RTC9259.20141056».expected,
  readBack «US:1023».site «US:1023».input «US:1023».expected]

private def literals12 : List (Lean.Json × Lean.Json) := [
  readBack «US:1063».site «US:1063».input «US:1063».expected,
  readBack «US:11».site «US:11».input «US:11».expected,
  readBack «US:111».site «US:111».input «US:111».expected,
  readBack «US:12».site «US:12».input «US:12».expected,
  readBack «US:1211».site «US:1211».input «US:1211».expected,
  readBack «US:1212».site «US:1212».input «US:1212».expected,
  readBack «US:1222».site «US:1222».input «US:1222».expected,
  readBack «US:139M».site «US:139M».input «US:139M».expected,
  readBack «US:1411».site «US:1411».input «US:1411».expected,
  readBack «US:1505».site «US:1505».input «US:1505».expected,
  readBack «US:151».site «US:151».input «US:151».expected,
  readBack «US:153».site «US:153».input «US:153».expected,
  readBack «US:164».site «US:164».input «US:164».expected,
  readBack «US:165».site «US:165».input «US:165».expected,
  readBack «US:2046».site «US:2046».input «US:2046».expected,
  readBack «US:224».site «US:224».input «US:224».expected,
  readBack «US:225».site «US:225».input «US:225».expected,
  readBack «US:226».site «US:226».input «US:226».expected,
  readBack «US:275».site «US:275».input «US:275».expected,
  readBack «US:3128».site «US:3128».input «US:3128».expected,
  readBack «US:3233».site «US:3233».input «US:3233».expected,
  readBack «US:3311».site «US:3311».input «US:3311».expected,
  readBack «US:37».site «US:37».input «US:37».expected,
  readBack «US:4084».site «US:4084».input «US:4084».expected,
  readBack «US:4227».site «US:4227».input «US:4227».expected,
  readBack «US:4405».site «US:4405».input «US:4405».expected,
  readBack «US:4414».site «US:4414».input «US:4414».expected,
  readBack «US:4484».site «US:4484».input «US:4484».expected,
  readBack «US:5».site «US:5».input «US:5».expected,
  readBack «US:5003».site «US:5003».input «US:5003».expected,
  readBack «US:5045».site «US:5045».input «US:5045».expected,
  readBack «US:5068».site «US:5068».input «US:5068».expected,
  readBack «US:5182».site «US:5182».input «US:5182».expected,
  readBack «US:5216».site «US:5216».input «US:5216».expected,
  readBack «US:5244».site «US:5244».input «US:5244».expected,
  readBack «US:5403».site «US:5403».input «US:5403».expected,
  readBack «US:5512».site «US:5512».input «US:5512».expected,
  readBack «US:5558».site «US:5558».input «US:5558».expected,
  readBack «US:5663».site «US:5663».input «US:5663».expected,
  readBack «US:591».site «US:591».input «US:591».expected,
  readBack «US:594».site «US:594».input «US:594».expected,
  readBack «US:6117».site «US:6117».input «US:6117».expected,
  readBack «US:6207».site «US:6207».input «US:6207».expected,
  readBack «US:6216».site «US:6216».input «US:6216».expected,
  readBack «US:63».site «US:63».input «US:63».expected,
  readBack «US:6327».site «US:6327».input «US:6327».expected,
  readBack «US:6422».site «US:6422».input «US:6422».expected,
  readBack «US:6533».site «US:6533».input «US:6533».expected]

private def literals13 : List (Lean.Json × Lean.Json) := [
  readBack «US:6612».site «US:6612».input «US:6612».expected,
  readBack «US:6864».site «US:6864».input «US:6864».expected,
  readBack «US:6904».site «US:6904».input «US:6904».expected,
  readBack «US:7012».site «US:7012».input «US:7012».expected,
  readBack «US:7103».site «US:7103».input «US:7103».expected,
  readBack «US:7124».site «US:7124».input «US:7124».expected,
  readBack «US:7328».site «US:7328».input «US:7328».expected,
  readBack «US:7410».site «US:7410».input «US:7410».expected,
  readBack «US:7437».site «US:7437».input «US:7437».expected,
  readBack «US:7465».site «US:7465».input «US:7465».expected,
  readBack «US:7487».site «US:7487».input «US:7487».expected,
  readBack «US:7703».site «US:7703».input «US:7703».expected,
  readBack «US:7806».site «US:7806».input «US:7806».expected,
  readBack «US:801».site «US:801».input «US:801».expected,
  readBack «US:841».site «US:841».input «US:841».expected,
  readBack «US:843».site «US:843».input «US:843».expected,
  readBack «US:845».site «US:845».input «US:845».expected,
  readBack «US:878».site «US:878».input «US:878».expected,
  readBack «US:885».site «US:885».input «US:885».expected,
  readBack «US:9001».site «US:9001».input «US:9001».expected,
  readBack «US:9031».site «US:9031».input «US:9031».expected,
  readBack «US:9500».site «US:9500».input «US:9500».expected,
  readBack «US:9834».site «US:9834».input «US:9834».expected]

def literals : List (Lean.Json × Lean.Json) := [literals0, literals1, literals2, literals3, literals4, literals5, literals6, literals7, literals8, literals9, literals10, literals11, literals12, literals13].flatten
end StatutoryChecks
