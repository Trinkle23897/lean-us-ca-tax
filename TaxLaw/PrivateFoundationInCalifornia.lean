import TaxLaw.ContinuingPrivateStatus
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EntityIncomeLaw

def charitableDisposition (s : StateExit) : List Finding :=
  let u := s.privateFoundation
  let r := endInState s
  let federal := u && s.qualifying507bor509aStatus && s.sentBoardFederalNotices
  let transfer := u && transfersQualify s
  let allowed := fun (n : Nat) (label : String) =>
    instructionIf (u && s.recipientsImmediatelyBeforeTransfer.any
      (fun d => d.clauseUnder23707b1A == n && qualifiedRecipient d)) label
  let excluded := fun (n : Nat) (label : String) =>
    instructionIf (u && s.recipientsImmediatelyBeforeTransfer.any
      (fun d => d.clauseUnder23707b1A == n)) ("Excluded distributee. " ++ label)
  [instructionIf r.1 "Private foundation status ends.",
   instructionIf (u && s.prescribedVoluntaryNoticeToBoard) "Voluntary notice.",
   instructionIf (u && s.terminatedByAGOrUnder507) "State or federal termination.",
   instructionIf (transfer || federal) "Mandatory status termination.",
   instructionIf transfer "All net assets to qualifying sixty-month recipients.",
   allowed 1 "Church or convention.",allowed 2 "Regular educational institution.",
   allowed 3 "Hospital, medical care or qualifying research.",allowed 4 "Publicly supported public-college foundation.",
   allowed 5 "Governmental unit.",allowed 6 "Publicly supported §170(c)(2) charity.",
   excluded 7 "Private operating foundation.",excluded 8 "Private flow-through foundation.",
   excluded 9 "Pooled designation fund.",excluded 10 "§509(a)(2) or (3) organization.",
   instructionIf federal "Federal qualification with copies of notices to FTB.",
   instructionIf r.2 "Transferee retains organizational continuity."]

structure StateCharterReview where
  charter : CharterCase
  educationalRegulationClass : Bool
  courtReformationStillPending : Bool
  deriving Repr, ToJson, FromJson

def stateInstrument (q : StateCharterReview) : List Finding :=
  let x := q.charter
  let n := x.notices
  let p := x.instrument
  let r := checkCharter true x
  let independentTest := !deemedByIRS true x
  let bar := independentTest && terminatedGiftBar x
  let badTerms := independentTest && (n.privateFoundation || x.trust4947) && !meetsInstrument true true x
  let badPeriod := independentTest && !x.exemptionForPeriodEstablishedUnder501c3Or23701d
  let old := independentTest && n.privateFoundation && n.formedStamp < 19700101
  let caseRelief := old && p.necessaryProceedingBegunBefore1972 && p.pendingAfter1971OrPostOrderInstrumentStillPreventsCompliance
  [instructionIf true "Apply §23701 status unless context requires otherwise.",
   instructionIf r.presumedPrivate "Presume private foundation absent timely notice." ++
     countIf r.caNonFoundationNoticeDeadline.isSome (noticeDeadline n),
   instructionIf (waiver true n) "Presumption exception.",
   instructionIf n.churchIntegratedAuxiliaryOrAssociation "Church exception.",
   instructionIf (!n.privateFoundation) "§23709 nonfoundation exception.",
   instructionIf n.exceptedByRegulation "FTB regulatory exception.",
   instructionIf (n.exceptedByRegulation && q.educationalRegulationClass) "Regular educational institution.",
   instructionIf (n.exceptedByRegulation && !q.educationalRegulationClass) "Other exempted class.",
   instructionIf bar "§507(c) levy bars the §24357 deduction.",
   instructionIf (bar && x.after507aNotice) "Any donor after termination notice.",
   instructionIf (bar && x.substantialContributorDuringOrAfterActionYear) "Substantial contributor from year of first action.",
   instructionIf (badTerms || badPeriod) "Deny §24357 separately.",
   instructionIf badTerms "For gift eligibility disregard proceeding and post-order exceptions.",
   instructionIf badPeriod "Establish §23701d or §501(c)(3) coverage for the period.",
   instructionIf (x.imposed507c && x.entireUnpaidTaxAbatedUnder507g) "Termination-tax gift bar lifted.",
   instructionIf r.termsPreventEntityExemption "Instrument prevents state exemption.",
   instructionIf (r.termsPreventEntityExemption && !p.requiresDistributionAvoiding4942) "Require §4942 distributions.",
   instructionIf (r.termsPreventEntityExemption &&
     !(p.barsSelfDealing4941 && p.barsExcessHoldings4943 && p.barsJeopardizingInvestments4944))
     "Prohibit self-dealing, excess holdings and jeopardizing investments.",
   instructionIf old "Legacy foundation.",
   instructionIf (old && p.yearBeganBefore1972) "Pre-1972 year exempt from instrument test.",
   instructionIf (caseRelief && q.courtReformationStillPending) "Instrument relief pending timely judicial reformation.",
   instructionIf (caseRelief && !q.courtReformationStillPending) "Relief for continuing post-order impossibility.",
   instructionIf n.privateFoundation "No inconsistent clauses required.",
   instructionIf (!independentTest) "Federal determination satisfies corresponding state requirements."]

def supportCodeOf : SupportItem → Nat
  | .giftGrantContributionOrFee _ => 1 | .nonUnrelatedFunctionGross _ => 2
  | .unrelatedNet .. => 3 | .interestDividendRentRoyalty .. => 4
  | .dedicatedTaxRevenues _ => 5 | .governmentFacilitiesOrServices .. => 6
  | .gainOnCapitalAsset | .valueOfTaxExemption => 7 | _ => 0

def reportedSupport (s : List SupportItem) (category : Nat) : Nat :=
  (s.map fun x => if category != 0 && category != supportCodeOf x then 0 else
    match incomeKind true x with | .support n | .grossInvestment n => n | _ => 0).sum

def foundationSupport (f : PrivateStatus × List SupportItem) : List Finding :=
  let r := foundationHistory f.1
  let dollars := fun (i : Nat) => amountIf true (reportedSupport f.2 i)
  [instructionIf (privateNow f.1) "Domestic or foreign private foundation.",
   instructionIf r.1 "Treat as private through termination.",
   countIf r.2.isSome (r.2.getD 0) ++
     instructionIf f.1.transferredBetweenFoundationsInReorganizationOrAdjustment "No new creation date for transferee.",
   dollars 0 ++ reviewIf (f.2.any (fun x => supportCodeOf x == 0)) "Statutory support list is nonexclusive. Classify remaining receipts.",
   dollars 1,dollars 2,dollars 3,dollars 4,dollars 5,dollars 6,
   countIf true (f.2.filter (fun x => supportCodeOf x == 7)).length,
   dollars 4 ++ instructionIf true "Investment income excludes amounts already used for §23731."]

def churchSupportHere : PrivateStatus × List SupportItem :=
  (⟨true,true,false,false,false,false,none,false⟩,[.giftGrantContributionOrFee 52000,
    .unrelatedNet true 1000,.interestDividendRentRoyalty 1200 1000,.gainOnCapitalAsset])

theorem gift_still_barred_in_proceedings :
    (checkCharter true disputedCharter).termsPreventEntityExemption = false ∧
    (checkCharter true disputedCharter).coveredGiftOrBequestBarred = true := by decide +kernel

theorem support_excludes_ubti_overlap :
    reportedSupport churchSupportHere.2 4 = 200 ∧ reportedSupport churchSupportHere.2 0 = 53200 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
