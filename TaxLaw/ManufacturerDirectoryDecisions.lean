import TaxLaw.MarketEntries
import TaxLaw.CigaretteLicensingDecisions
import TaxLaw.QuarterReceipts
import TaxLaw.ReleaseClocks

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive BrandCertificate where
  | completeFamilies | attribution | precedingUnits | currentBrands | discontinued | otherFabricators | qualifiedAccount | approvedAgreement | allFabrication | hsc104555 | licensed86 | bankInfo | accountIDs | depositProof | withdrawals | foreignDeclarations | contactAndPermits | licensedManufacturer | testedMarked | fullMSAUnlessDisputed | fullyEscrowed | customsCopies | brandReport | licensedImporters | suppliedCopies | authorized6103c | renewalPaid | registered | localAgent | agentNoticeAndProof | importerAgents | jenkinsAssured | deliveryAssured | stampingAssured | lawsAssured | compliantBond
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ApplicableTTB where
  | excise | manufacturing | warehouse | entry | successor | other
  deriving Repr, DecidableEq, ToJson, FromJson
def brandNotifiedBy (today : California.Date) (date : Option California.Date) :=
  date.any (fun d => today.valid && d.valid && d.stamp ≤ today.stamp)

def completedWithin (days : Nat) (start finish : Option California.Date) :=
  finish.any (fun e => start.any (fun d => d.valid && e.valid && d.stamp ≤ e.stamp &&
    e.stamp ≤ (California.Statute.plusDays days d).stamp))

def requiredLead (days : Nat) (notice eventDay : Option California.Date) :=
  eventDay.any (fun e => notice.any (fun d => d.valid && e.valid &&
    (California.Statute.plusDays days d).stamp ≤ e.stamp))

def directoryCivilCeiling (retailCents : Nat) := max 500000 (5*retailCents)

structure DirectoryProceeding where
  units : Nat := 0
  recordsYears : Nat := 0
  highestYearEscrowCents : Nat := 0
  postedBondCents : Nat := 0
  largestTermYears : Nat := 0
  noncompliantDays : Nat := 0
  unreportedRetailCents : Nat := 0
  retailAtIssueCents : Nat := 0
  prosecutionCostsDollars : Nat := 0
  summonsDays : Nat := 0
  violations : Nat := 0
  stampQuantity : Nat := 0
  faceValueCents : Nat := 0
  otpPaidCents : Nat := 0
  coveredMaker : Bool := false
  covered104556 : Bool := false
  participating : Bool := false
  foreignMade : Bool := false
  nonresident : Bool := false
  attorneyCure : Bool := false
  priorReimbursementDue : Bool := false
  reimbursedDistributor : Bool := false
  defaultEscrow : Bool := false
  debtJudgment : Bool := false
  lackAssurance : Bool := false
  intentionalMisrepresentation : Bool := false
  offersDelivery : Bool := false
  elevated : Bool := false
  officialPendingRetention : Bool := false
  continuedBondOrder : Bool := false
  listedLastYear : Bool := false
  recentEscrowDeficiency : Bool := false
  promptAndInnocent : Bool := false
  disputeDocumented : Bool := false
  recentRemoval : Bool := false
  litigation : Bool := false
  directRemote : Bool := false
  courtTobaccoFinding : Bool := false
  revokedTrade : Bool := false
  courtLabelFinding : Bool := false
  missingDistributorData : Bool := false
  indirectPurchases : Bool := false
  untimelyFilings : Bool := false
  existingListedFamilyStyle : Bool := false
  listedMaker : Bool := false
  licensedDistributor : Bool := false
  licensedRetailer : Bool := false
  licensedWholesaler : Bool := false
  pendingWithdrawal : Bool := false
  servedEarlierThanSale : Bool := false
  notifiedOfOrder : Bool := false
  filedWritPending : Bool := false
  stamped : Bool := false
  retailTransitionUse : Bool := false
  stampOrPay : Bool := false
  offerOrShipOrImport : Bool := false
  saleDistribution : Bool := false
  holdings : Bool := false
  intendedViolationKnown : Bool := false
  currentEmail : Bool := false
  latestReceiptCopy : Bool := false
  quarterViolation : Bool := false
  extraInfoViolation : Bool := false
  monthlyReportingViolation : Bool := false
  verifiedOfficialFinding : Bool := false
  proofDefenseFamilyStyle : Bool := false
  writtenRemovalNotified : Bool := false
  satisfiesCreditRegulations : Bool := false
  receivedDownstreamPayment : Bool := false
  sameDayBeforeReceipt : Bool := false
  agentQuits : Bool := false
  gaveSecretaryCopies : Bool := false
  forwardedToLastAddress : Bool := false
  requestedData : Bool := false
  protectedDisclosure : Bool := false
  approvedClearinghouse : Bool := false
  confidentiality : Bool := false
  proofRequested : Bool := false
  supplementalRequest : Bool := false
  installmentRegulation : Bool := false
  falseCertification : Bool := false
  falseParticipation : Bool := false
  falseEscrow : Bool := false
  falseCompliance : Bool := false
  writtenAssurance : Bool := false
  knowinglyFalse : Bool := false
  swornReasonableCause : Bool := false
  courtProcess : Bool := false
  contraryOrStateDispute : Bool := false
  admissibleEnglish : Bool := false
  departmentUpdated : Bool := false
  noticesToLicensees : Bool := false
  shareAuthorizedMSA : Bool := false
  formsViolation : Bool := false
  day : California.Date := ⟨2025,1,1⟩
  certified : Option California.Date := none
  changeNotice : Option California.Date := none
  brandChange : Option California.Date := none
  paymentNotice : Option California.Date := none
  finalOrder : Option California.Date := none
  cured : Option California.Date := none
  recommendation : Option California.Date := none
  customerWarning : Option California.Date := none
  removalDate : Option California.Date := none
  receivedRemoval : Option California.Date := none
  finalActionNotice : Option California.Date := none
  customerCopy : Option California.Date := none
  agentChange : Option California.Date := none
  agentAdvance : Option California.Date := none
  agentReplacement : Option California.Date := none
  completeReceipt : Option California.Date := none
  formDeficiencyNotice : Option California.Date := none
  compliantReturnsAt : Option California.Date := none
  earlierReportBy : Option California.Date := none
  proof : List BrandCertificate := []
  returns : List ApplicableTTB := []
  recentCoveredAndNationwide : List (Nat × Nat) := []
  falseReturnRetailCents : List Nat := []
  holidays : List California.Date := []
  sale : Option ExciseLicenseReview := none
  deriving Repr, FromJson, ToJson

structure ListingConsequences where
  nonparticipating : Bool
  certified : Bool
  recordsRetained : Bool
  agentSatisfied : Bool
  agencyChange : Bool
  defaultSecretary : Bool
  jointImporter : Bool
  nonCert : Bool
  returnsOK : Bool
  removeForReports : Bool
  correctionDue : Option California.Date
  reportPenaltiesCents : List Nat
  assuranceRequired : Bool
  disqualifying : Bool
  escrowCure : Bool
  riskIndicators : List Bool
  mayElevate : Bool
  requiredBondCents : Nat
  bondOK : Bool
  admissible : Bool
  renewalCharge : Nat
  renewable : Bool
  acknowledgeBy : Option California.Date
  judicialStay : Bool
  pendingConditions : Bool
  customerWarningDue : Option California.Date
  customerCopyTimely : Bool
  removed : Bool
  retailGrace : Bool
  contraband : Bool
  stampOffense : Bool
  saleOffense : Bool
  intentOffense : Bool
  offense : Bool
  defense : Bool
  monthlyPenaltyCents : Nat
  quarterDue : California.Date
  maySuspend : Bool
  departmentCeilingCents : Nat
  courtCeilingCents : Nat
  certificationCeiling : Nat
  window : Bool
  stampCreditMillionths : Nat
  otherCreditCents : Nat
  passThroughMillionths : Nat
  restoreBlocked : Bool
  falseStatements : Nat
  seizure : Option DistributorDecisions
  deriving Repr, DecidableEq, ToJson

def reviewDirectory (x : DirectoryProceeding) : ListingConsequences :=
  let day := x.day
  let h (f : BrandCertificate) := x.proof.contains f
  let non := x.coveredMaker && !x.participating
  let onTime := x.certified.any (fun t => t.valid && t.year == day.year && t.stamp ≤ day.stamp && t.stamp ≤ day.year*10000+430)
  let foreign := !x.foreignMade || (h .contactAndPermits && h .licensedImporters)
  let agent := h .registered || (h .localAgent && h .agentNoticeAndProof)
  let changed := x.agentChange.isNone || if x.agentQuits then
    completedWithin 5 x.agentChange x.agentAdvance && completedWithin 5 x.agentChange x.agentReplacement
    else requiredLead 30 x.agentAdvance x.agentChange && requiredLead 5 x.agentReplacement x.agentChange
  let agency := agent && changed && (!x.foreignMade || h .importerAgents)
  let escrow := [BrandCertificate.qualifiedAccount,.approvedAgreement,.allFabrication,.fullyEscrowed].all h
  let extra := [.precedingUnits,.currentBrands,.discontinued,.otherFabricators,.hsc104555,.licensed86,
                .bankInfo,.accountIDs,.depositProof,.withdrawals].all h
  let common := h .completeFamilies && h .attribution && foreign &&
    (x.brandChange.isNone || requiredLead 30 x.changeNotice x.brandChange)
  let nonCertified := agency && escrow && extra && (!x.foreignMade || h .foreignDeclarations)
  let certified := day.valid && common && x.coveredMaker && onTime &&
    (if x.participating then h .fullMSAUnlessDisputed else nonCertified)
  let returnsOK := (h .suppliedCopies || h .authorized6103c) &&
    (!x.foreignMade || (h .customsCopies && h .brandReport && h .licensedImporters))
  let formDeadline := (x.formDeficiencyNotice.filter (·.valid)).map (California.Statute.plusDays 30)
  let removeByReport := x.formsViolation && !completedWithin 30 x.formDeficiencyNotice x.compliantReturnsAt &&
    formDeadline.any (fun t => t.stamp < day.stamp)
  let delivery := x.offersDelivery || x.sale.any (fun a => (decideDistributor a).delivery)
  let assured := !delivery || ([.jenkinsAssured,.deliveryAssured,.stampingAssured,.lawsAssured].all h &&
    !x.sale.any (fun a => (decideDistributor a).violation))
  let grounds := !assured || x.debtJudgment ||
    (non && (x.defaultEscrow || x.lackAssurance || x.intentionalMisrepresentation))
  let cured := (x.promptAndInnocent && completedWithin 180 x.paymentNotice x.cured) ||
    (x.disputeDocumented && completedWithin 180 x.finalOrder x.cured)
  let low := (x.recentCoveredAndNationwide.take 3).any (fun (a,b) => 5*a < 4*b)
  let indicators := [x.recentEscrowDeficiency && !cured,x.recentRemoval,x.litigation,x.directRemote,
        x.courtTobaccoFinding,x.revokedTrade,x.courtLabelFinding,low,day.year ≥ 2023 && x.missingDistributorData,
        x.indirectPurchases,x.untimelyFilings]
  let bond := non && (!x.listedLastYear || x.elevated || (x.continuedBondOrder && x.largestTermYears ≤ 3))
  let amount := if bond then max 5000000 x.highestYearEscrowCents else 0
  let bondOK := !bond || (h .compliantBond && x.postedBondCents ≥ amount)
  let eligible := day.valid && x.coveredMaker && (certified || (non && x.attorneyCure)) &&
    h .licensedManufacturer && h .testedMarked && returnsOK && !removeByReport && !grounds &&
    bondOK && (!x.priorReimbursementDue || x.reimbursedDistributor)
  let stayed := x.notifiedOfOrder && x.filedWritPending &&
    (if x.participating then h .fullMSAUnlessDisputed else h .fullyEscrowed)
  let removed := !stayed && brandNotifiedBy day x.removalDate
  let trade := x.licensedDistributor || x.licensedWholesaler
  let notice := brandNotifiedBy day x.recommendation && !x.pendingWithdrawal
  let beforeSale := completedWithin 7 x.recommendation x.customerWarning &&
    brandNotifiedBy day x.customerWarning && x.servedEarlierThanSale
  let pending := !notice || !trade || (completedWithin 40 x.recommendation (some day) &&
    (!x.saleDistribution || beforeSale))
  let grace := removed && x.licensedRetailer && x.stamped && x.retailTransitionUse &&
    completedWithin 60 x.removalDate (some day)
  let listed := x.existingListedFamilyStyle && x.listedMaker && !removed
  let allowed := listed && pending
  let stampViolation := x.covered104556 && x.stampOrPay && !allowed
  let saleViolation := x.covered104556 && (x.offerOrShipOrImport || x.saleDistribution) && !allowed && !grace
  let intended := x.covered104556 && x.intendedViolationKnown && (x.saleDistribution || x.holdings)
  let breach := stampViolation || saleViolation || intended
  let defense := x.licensedDistributor && (x.proofDefenseFamilyStyle ||
    (x.latestReceiptCopy && x.currentEmail && !x.writtenRemovalNotified && !brandNotifiedBy day x.receivedRemoval))
  let liable := breach && !defense
  let official := x.verifiedOfficialFinding && x.licensedDistributor && (liable || x.quarterViolation)
  let ceiling := directoryCivilCeiling x.retailAtIssueCents
  let preNotice := x.receivedRemoval.isNone || x.receivedRemoval.any
    (fun d => d.valid && (day.stamp < d.stamp || (day == d && x.sameDayBeforeReceipt)))
  let window := x.covered104556 && removed && x.licensedDistributor && x.stampOrPay && preNotice
  let credit := window && x.satisfiesCreditRegulations && (x.stampQuantity == 0 || x.otpPaidCents == 0)
  let stampTax := if credit then Stamped.priceUnits x.stampQuantity x.faceValueCents else 0
  let otherTax := if credit then x.otpPaidCents else 0
  { nonparticipating := non
    certified := certified
    recordsRetained := x.recordsYears ≥ 5
    agentSatisfied := agency
    agencyChange := changed
    defaultSecretary := non && (x.nonresident || x.foreignMade) && !agent
    jointImporter := non && x.foreignMade
    nonCert := non && nonCertified
    returnsOK := returnsOK
    removeForReports := removeByReport
    correctionDue := formDeadline
    reportPenaltiesCents := x.falseReturnRetailCents.map directoryCivilCeiling
    assuranceRequired := delivery
    disqualifying := grounds
    escrowCure := cured
    riskIndicators := indicators
    mayElevate := non && indicators.contains true
    requiredBondCents := amount
    bondOK := bondOK
    admissible := eligible && (!(window || x.priorReimbursementDue) || x.reimbursedDistributor)
    renewalCharge := if day.year ≥ 2023 && x.coveredMaker then 1000 else 0
    renewable := eligible && (!window || x.reimbursedDistributor) && (day.year < 2023 || h .renewalPaid)
    acknowledgeBy := (x.completeReceipt.filter (·.valid)).bind (fun t => TraderRights.businessAfter t 7 x.holidays)
    judicialStay := stayed
    pendingConditions := pending
    customerWarningDue := x.recommendation.map (California.Statute.plusDays 7)
    customerCopyTimely := completedWithin 7 x.finalActionNotice x.customerCopy
    removed := removed
    retailGrace := grace
    contraband := removed && !completedWithin 60 x.removalDate (some day)
    stampOffense := stampViolation
    saleOffense := saleViolation
    intentOffense := intended
    offense := breach
    defense := defense
    monthlyPenaltyCents := if x.monthlyReportingViolation then directoryCivilCeiling x.unreportedRetailCents else 0
    quarterDue := x.earlierReportBy.getD (California.Statute.plusDays 25 (HistoricalLevies.quarterLast day))
    maySuspend := official
    departmentCeilingCents := if official && liable && x.violations ≥ 2 then ceiling else 0
    courtCeilingCents := if x.verifiedOfficialFinding && (liable || x.quarterViolation || x.extraInfoViolation) then ceiling else 0
    certificationCeiling := if x.verifiedOfficialFinding && non && !certified then 1000*x.noncompliantDays else 0
    window := window
    stampCreditMillionths := stampTax
    otherCreditCents := otherTax
    passThroughMillionths := if x.receivedDownstreamPayment then stampTax+10000*otherTax else 0
    restoreBlocked := (window || x.priorReimbursementDue) && !x.reimbursedDistributor
    falseStatements := [x.falseCertification,x.falseParticipation,x.falseEscrow,x.falseCompliance].count true
    seizure := x.sale.map (fun a => decideDistributor {a with directoryViolation := a.directoryViolation || stampViolation || (removed && !completedWithin 60 x.removalDate (some day))}) }

def applyReviewDirectory (x : DirectoryProceeding) := some (reviewDirectory x)
def noticeAndCredit (elapsed : Nat) : DirectoryProceeding :=
  let removed : California.Date := ⟨2025,5,1⟩
  {day := California.Statute.plusDays elapsed removed, removalDate := some removed, receivedRemoval := some ⟨2025,5,3⟩,
   licensedRetailer := true, saleDistribution := true, covered104556 := true, stamped := true, retailTransitionUse := true}

def dutyBeforeNotice : DirectoryProceeding :=
  {noticeAndCredit 1 with
    licensedRetailer := false, licensedDistributor := true, stampOrPay := true,
    satisfiesCreditRegulations := true, receivedDownstreamPayment := true, stampQuantity := 1,
    faceValueCents := 287, latestReceiptCopy := true, currentEmail := true}

theorem delisting_windows_and_pass_through :
    (reviewDirectory (noticeAndCredit 60)).saleOffense = false ∧
    (reviewDirectory (noticeAndCredit 61)).contraband = true ∧
    (reviewDirectory dutyBeforeNotice).passThroughMillionths = 2861500 ∧
    (reviewDirectory dutyBeforeNotice).defense = true ∧
    (reviewDirectory dutyBeforeNotice).restoreBlocked = true := by decide +kernel

def manufacturerListing30165_1Rows (x : DirectoryProceeding) : TradeRows :=
  let v := reviewDirectory x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let non := v.nonparticipating
  let has (k : BrandCertificate) := x.proof.contains k
  let proof (k : BrandCertificate) := ok (has k)
  let needs (k : BrandCertificate) := ok (non && has k)
  let risk (k : Nat) := ok (non && v.riskIndicators[k]?.getD false)
  let size := x.retailAtIssueCents
  let penalty (p : Nat) := pay (p > 0) p
  let seller := x.licensedDistributor

  [[ok x.covered104556],
   [traceIf x.coveredMaker "California Department of Tax and Fee Administration"],
   [proof .completeFamilies],
   [proof .completeFamilies],
   [ok x.covered104556],
   [ok x.existingListedFamilyStyle],
   [ok seller],
   [proof .fullMSAUnlessDisputed],
   [ok non],
   [ok x.participating],
   [proof .qualifiedAccount],
   [ok x.coveredMaker],
   [countIf true x.units],
   [dateIf x.coveredMaker ⟨x.day.year,4,30⟩, ok v.certified],
   [ok (x.participating && has .completeFamilies && (x.brandChange.isNone || requiredLead 30 x.changeNotice x.brandChange))],
   [needs .completeFamilies],
   [needs .precedingUnits],
   [needs .currentBrands],
   [needs .discontinued],
   [needs .otherFabricators],
   [ok v.nonCert],
   [ok v.agentSatisfied],
   [ok (non && has .qualifiedAccount && has .approvedAgreement && has .allFabrication)],
   [needs .qualifiedAccount],
   [needs .approvedAgreement],
   [needs .allFabrication],
   [ok (non && has .hsc104555 && has .licensed86)],
   [needs .hsc104555],
   [needs .licensed86],
   [ok (non && [BrandCertificate.bankInfo,.accountIDs,.depositProof,.withdrawals].all has)],
   [needs .bankInfo],
   [needs .accountIDs],
   [needs .depositProof],
   [needs .withdrawals],
   [needs .foreignDeclarations],
   [proof .attribution],
   [ok (x.participating && has .attribution)],
   [needs .attribution],
   [traceIf x.coveredMaker "State may contest attribution"],
   [ok v.recordsRetained],
   [ok v.admissible],
   [ok (!v.admissible)],
   [ok (x.participating && !v.certified)],
   [ok (non && !v.certified && !x.attorneyCure)],
   [ok (!has .licensedManufacturer)],
   [ok v.disqualifying],
   [ok (non && x.defaultEscrow)],
   [ok x.debtJudgment],
   [ok (non && x.lackAssurance)],
   [ok (non && x.intentionalMisrepresentation)],
   [ok v.assuranceRequired],
   [proof .jenkinsAssured],
   [proof .deliveryAssured],
   [proof .stampingAssured],
   [proof .lawsAssured],
   [proof .testedMarked],
   [dateIf true ⟨x.day.year,4,29⟩, val x.coveredMaker v.renewalCharge, ok (v.renewable || x.officialPendingRetention)],
   [ok (x.departmentUpdated && x.noticesToLicensees)],
   [day x.recommendation],
   [day v.customerWarningDue, ok v.pendingConditions],
   [ok (v.removed && v.customerCopyTimely)],
   [ok v.retailGrace],
   [ok v.contraband],
   [ok (x.pendingWithdrawal && v.customerCopyTimely)],
   [ok x.requestedData],
   [ok (v.requiredBondCents > 0)],
   [ok v.bondOK],
   [pay non v.requiredBondCents],
   [ok v.mayElevate],
   [risk 0],
   [ok (x.promptAndInnocent && completedWithin 180 x.paymentNotice x.cured)],
   [ok (x.disputeDocumented && completedWithin 180 x.finalOrder x.cured)],
   [risk 1],
   [risk 2],
   [risk 3],
   [risk 4],
   [risk 5],
   [risk 6],
   [risk 7],
   [risk 8],
   [risk 9],
   [risk 10],
   [ok (non && !x.listedLastYear)],
   [day v.acknowledgeBy],
   [ok (v.removed && x.notifiedOfOrder)],
   [ok v.judicialStay],
   [ok v.stampOffense],
   [ok v.saleOffense],
   [ok v.intentOffense],
   [ok (v.intentOffense && x.saleDistribution)],
   [ok (v.intentOffense && x.holdings)],
   [ok v.agentSatisfied],
   [ok v.agencyChange],
   [ok v.defaultSecretary],
   [ok (v.defaultSecretary && x.gaveSecretaryCopies)],
   [ok x.forwardedToLastAddress],
   [ok v.jointImporter, penalty v.monthlyPenaltyCents],
   [pay x.monthlyReportingViolation (5*x.unreportedRetailCents)],
   [val x.monthlyReportingViolation 5000],
   [dateIf seller v.quarterDue, ok v.recordsRetained],
   [ok x.requestedData],
   [ok x.protectedDisclosure],
   [ok x.approvedClearinghouse],
   [ok x.confidentiality],
   [ok (non && x.proofRequested)],
   [ok x.supplementalRequest],
   [ok (non && x.installmentRegulation)],
   [ok v.maySuspend],
   [countIf v.maySuspend x.violations],
   [penalty v.departmentCeilingCents],
   [pay (v.departmentCeilingCents>0) (5*size)],
   [val (v.departmentCeilingCents>0) 5000],
   [ok v.defense],
   [ok x.proofDefenseFamilyStyle],
   [ok x.latestReceiptCopy],
   [ok (x.writtenRemovalNotified || !x.currentEmail)],
   [penalty v.courtCeilingCents],
   [pay (v.courtCeilingCents>0) (5*size)],
   [val (v.courtCeilingCents>0) 5000],
   [ok (non && !v.certified)],
   [val non v.certificationCeiling],
   [traceIf (non && !v.certified && !x.attorneyCure) "Possible injunction until cure"],
   [ok v.intentOffense],
   [ok v.window],
   [ratioIf v.window v.passThroughMillionths 1000000],
   [ok v.restoreBlocked],
   [countIf x.coveredMaker v.falseStatements],
   [ok x.falseCertification],
   [ok x.falseParticipation],
   [ok x.falseEscrow],
   [ok x.falseCompliance],
   [ok v.offense],
   [ok x.writtenAssurance, val x.knowinglyFalse 1000],
   [traceIf x.coveredMaker "Attorney General regulation authority"],
   [val x.courtProcess x.prosecutionCostsDollars],
   [ok x.courtProcess],
   [ok x.courtProcess],
   [ok (non || v.jointImporter)],
   [ok (seller || x.licensedRetailer || x.licensedWholesaler)],
   [ok v.assuranceRequired],
   [ok (x.swornReasonableCause && 2 ≤ x.summonsDays && x.summonsDays ≤ 5)],
   [ok (x.courtProcess && !x.contraryOrStateDispute)],
   [ok x.admissibleEnglish],
   [traceIf x.courtProcess "Additional remedies except as expressly limited"]]

def manufacturerListing30165_2Rows (x : DirectoryProceeding) : TradeRows :=
  let v := reviewDirectory x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let has (k : BrandCertificate) := x.proof.contains k
  let proof (k : BrandCertificate) := ok (has k)
  let form (k : ApplicableTTB) := ok (x.returns.contains k)
  let incoming := x.foreignMade

  [[countIf true x.returns.length],
   [form .excise],
   [form .manufacturing],
   [form .warehouse],
   [form .entry],
   [form .successor],
   [ok v.returnsOK],
   [proof .suppliedCopies],
   [proof .authorized6103c],
   [ok incoming],
   [proof .customsCopies],
   [proof .brandReport],
   [proof .licensedImporters],
   [ok x.confidentiality],
   [ok x.shareAuthorizedMSA],
   [day v.correctionDue, ok v.removeForReports],
   [pay true v.reportPenaltiesCents.sum],
   [pay true (5*x.falseReturnRetailCents.sum)],
   [val (!v.reportPenaltiesCents.isEmpty) 5000],
   [countIf true v.reportPenaltiesCents.length],
   [traceIf x.coveredMaker "Attorney General rules for compliance"]]

def manufacturerListing30177_5Rows (x : DirectoryProceeding) : TradeRows :=
  let v := reviewDirectory x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[ratioIf v.window v.stampCreditMillionths 1000000],
   [pay v.window v.otherCreditCents]]

def listedTobaccoBrandsCalcRule (k : String) (x : DirectoryProceeding) : Option (Resolution ListingConsequences) := do
  guard (["CA:30165.1@RTC30165.1.20224546","CA:30165.2@RTC30165.2.20224547","CA:30177.5@RTC30177.5.20038909"].contains k)
  let r ← applyReviewDirectory x
  return .onlyWhen true r r

theorem listedTobaccoBrandsCalc_exact (k : String) (x : DirectoryProceeding) (r : ListingConsequences) :
    resolve (listedTobaccoBrandsCalcRule k) x = some r ↔ permits (listedTobaccoBrandsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ListedTobaccoBrandsQuestion where
  | manufacturerListing30165_1 (facts : DirectoryProceeding)
  | manufacturerListing30165_2 (facts : DirectoryProceeding)
  | manufacturerListing30177_5 (facts : DirectoryProceeding)
  deriving Repr, ToJson, FromJson

def listedTobaccoBrandsPlan : ListedTobaccoBrandsQuestion → Plan TradeEffect
  | .manufacturerListing30165_1 x => ⟨"CA:30165.1@RTC30165.1.20224546",manufacturerListing30165_1Rows x⟩
  | .manufacturerListing30165_2 x => ⟨"CA:30165.2@RTC30165.2.20224547",manufacturerListing30165_2Rows x⟩
  | .manufacturerListing30177_5 x => ⟨"CA:30177.5@RTC30177.5.20038909",manufacturerListing30177_5Rows x⟩

abbrev listedTobaccoBrandsRule := readPlan listedTobaccoBrandsPlan
theorem listedTobaccoBrands_cases (k : String) (x : ListedTobaccoBrandsQuestion) (v : Judgments TradeEffect) :
    resolve (listedTobaccoBrandsRule k) x = some v ↔ permits (listedTobaccoBrandsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
