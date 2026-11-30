import TaxLaw.BackupPaymentFacts

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

def reportableBackupRows (x : BackupCheck) (a : Option BackupAmounts) : TradeRows :=
  let k := x.category
  let valid := a.any (·.reportable)
  let dividend := interestGroup k
  let amount := moneySubjectToBackup x
  let cumulative := x.earlierAggregate+x.amount
  let small := x.regulationAllowsTenDollarException
  let six := k==.payment6041 || k==.service6041A
  let network := k==.thirdParty
  let redeem := x.couponOrSavingsRedemption || x.similarRegulatedInterest
  let use := fun cat => valueIf (valid && k==cat) amount
  [[traceIf valid "Reportable payment", checkIf a.isNone "Review TIN, notices, payment and dates"],
   [traceIf (valid && a.any (·.missing)) "Missing TIN"],[traceIf (valid && a.any (·.mismatch)) "Incorrect TIN notice"],
   [traceIf (valid && a.any (·.notifiedUnderreporting)) "C notice"],[traceIf (valid && a.any (·.uncertified)) "Certification"],
   [ratioIf valid ((a.map (·.usCents)).getD 0) 100,ratioIf (a.any (·.stateReplacesOther)) ((a.map (·.caCents)).getD 0) 100],
   [traceIf (allowCTrigger x) "Underreporting and certification triggers available"],
   [traceIf valid "Reporting rules"],[valueIf valid amount],
   [valueIf (valid && dividend) amount],[valueIf (valid && !dividend) amount],
   [traceIf dividend "Interest or dividend"],[use .interest],[use .dividend],[use .patronage],
   [traceIf (k==.patronage && 2*amount<x.amount) "Below half in money, restrict to TIN triggers"],
   [traceIf (!dividend && valid) "Other reportable"],[use .payment6041],[use .service6041A],
   [use .proceeds6045],[use .fishermen],[use .royalty],[use .card,use .thirdParty],
   [traceIf x.categoryAndPayeeReportable "Ignore ordinary form minimum unless specifically required here"],
   [traceIf (small && x.amount≤10 && x.annualized≤10) "Small payment exception"],
   [valueIf (small && x.amount≤10) x.amount],[valueIf (small && x.annualized≤10) x.annualized],
   [traceIf (six && valid) "Reportable at source"],
   [valueIf (six && cumulative≥600) cumulative,traceIf six "2025 threshold $600"],
   [traceIf (six && x.priorReturnRequiredForPayee) "Prior return"],
   [traceIf (six && x.priorBackupRequired) "Prior withholding requirement"],
   [traceIf redeem "Limit C and D triggers"],[traceIf x.couponOrSavingsRedemption "Coupon or savings bond"],
   [traceIf x.similarRegulatedInterest "Similar interest"],[traceIf redeem "Include in underreporting determination"],
   [traceIf (network && valid) "Network payment"],
   [countIf (network && x.networkTransactionsThroughPayment>200) x.networkTransactionsThroughPayment],
   [valueIf (network && cumulative>20000) cumulative],
   [traceIf (network && x.priorNetworkReportable) "Prior-year override"]]

def underreportBackupRows (x : BackupCheck) (a : Option BackupAmounts) : TradeRows :=
  let c := x.underreported
  let actionable := maySendCNotice c
  let short := c.filedWithOmission || c.noReturnThoughRequired
  let why := c.result.map (·.reason)
  let received := c.payorReceived.isSome
  let stop := received && why.isSome
  let due := (c.result.map certifyBy3406).getD x.day
  let expedited := c.result.any quickStop
  let listed := c.requestedPayorAndBrokerList && received
  [[traceIf actionable "Notice conditions"],[traceIf short "Determination of underreporting"],
   [countIf (noticeHistorySufficient c) c.noticesMailed.length],
   [traceIf (c.filedWithOmission && c.deficiencyAssessed) "Deficiency assessed"],
   [traceIf actionable "Notify withholding without disclosing reasons"],
   [traceIf short "Underreporting"],[traceIf c.filedWithOmission "Omitted payment"],
   [traceIf c.noReturnThoughRequired "Omitted return"],
   [traceIf why.isSome "Relief determination"],[traceIf (why==some .noUnderstatement) "No understatement"],
   [traceIf (why==some .correctedAndPaid) "Corrected and paid"],[traceIf (why==some .hardshipNoRecurrence) "Hardship"],
   [traceIf (why==some .dispute) "Bona fide dispute"],[traceIf why.isSome "Relief required"],
   [traceIf why.isSome "Check prior payor notice"],
   [traceIf (why.isSome && !received) "Furnish payee certification and suppress withholding notice"],
   [traceIf stop "Terminate prior notice"],[traceIf stop "Written certification"],
   [traceIf stop "Notify payors and brokers"],[countIf stop ((c.result.map (fun y => octoberCutoff y.found)).getD 0)],
   [dateIf (stop && !expedited) due],[traceIf (stop && expedited) "Expedited action"],
   [traceIf (stop && why==some .noUnderstatement) "No omission"],[traceIf (stop && why==some .hardshipNoRecurrence) "Hardship"],
   [dateIf (stop && expedited) due],[traceIf received "Procedure for requesting relief"],
   [traceIf received "May request determination"],[traceIf received "May submit evidence"],
   [traceIf (a.any (fun v => v.notifiedUnderreporting && v.usCents>0)) "Notify payee as withholding begins"],
   [traceIf listed "Supply identities to Secretary"],[traceIf listed "All relevant payors"],[traceIf listed "All relevant brokers"],
   [traceIf (received || x.broker.priorBrokerCNotice) "Broker may receive C notice"]]

def brokerBackupRows (x : BackupCheck) (a : Option BackupAmounts) : TradeRows :=
  let b := x.broker
  let tradable := tradable3406 b
  let broker := tradable && intermediary b
  let fail := a.any (·.uncertified)
  let report := brokerReportingRequired b
  let grand := x.legacyInterestContract
  let old := b.accountBefore1984 && b.brokerActiveIn1983
  [[traceIf fail "Missing certification under penalties of perjury"],[traceIf (tradable && fail) "Instrument certification failure"],
   [traceIf (tradable && b.acquiredDirectly) "Direct acquisition"],[traceIf (tradable && b.payorNominee) "Held as nominee"],
   [traceIf report "Broker notice required"],[traceIf broker "Tradable instrument through broker"],
   [traceIf report "Acquisition trigger"],[traceIf (report && b.brokerLackedTIN) "Missing TIN"],
   [traceIf (report && b.brokerPriorIncorrectNotice) "Prior incorrect TIN notice"],
   [traceIf (report && b.priorBrokerCNotice) "Prior C notice"],
   [traceIf (report && !b.brokerPreviouslyCertified && !b.certifiedWithAcquisition) "No broker certification"],
   [dateIf report (California.Statute.plusDays 15 (b.acquisitionDate.getD x.day))],
   [traceIf broker "Broker certification"],[traceIf (broker && b.brokerPreviouslyCertified) "Previously certified"],
   [traceIf (broker && b.certifiedWithAcquisition) "Certified with acquisition"],
   [traceIf grand "Pre-1984 certification exception"],[traceIf (grand && x.category==.interest) "Interest"],
   [traceIf (grand && x.category==.dividend) "Dividend"],[traceIf (grand && x.category==.patronage) "Patronage dividend"],
   [traceIf (broker && old && !b.priorBrokerCNotice) "Preexisting active broker account"],
   [traceIf b.accountBefore1984 "Pre-1984"],[traceIf b.brokerActiveIn1983 "1983 activity"],
   [traceIf (old && b.priorBrokerCNotice) "C notice defeats account exception"]]

def withholdingClockRows (x : BackupCheck) (a : Option BackupAmounts) : TradeRows :=
  let c := x.underreported
  let b := x.broker
  let incorrect := x.incorrectNotice.isSome
  let r := c.result
  let whenKnown := fun (v : Option California.Date) => dateIf v.isSome (v.getD x.day)
  let after := fun (d : Option California.Date) => (beginOnNotice x d).getD false
  let early := x.daysBeforeStart<30
  let lower := x.electedCessationDelay<30
  let notified := c.payorReceived.isSome
  let corrected := correctiveNumber x
  let exempt := x.exemptOrganizationOrGovernment || x.exemptByRegulation
  [[traceIf (a.any (·.missing)) "While valid TIN missing"],[traceIf (a.any (·.mismatch)) "Incorrect TIN period"],
   [traceIf (after x.incorrectNotice) "After waiting period"],[whenKnown corrected],
   [traceIf (a.any (·.notifiedUnderreporting)) "Underreporting period"],
   [traceIf (after c.payorReceived) "After payor notice delay"],
   [traceIf (notified && beforeCessation x (r.bind withholdingStop) false) "Before stop date"],
   [whenKnown (r.bind withholdingStop)],[whenKnown (r.bind (·.payorNotified))],[whenKnown (r.bind (·.payeeSentCertificate))],
   [whenKnown (r.map effectiveStop)],[whenKnown ((r.filter (fun z => !quickStop z)).map effectiveStop)],
   [whenKnown ((r.filter quickStop).map effectiveStop)],
   [traceIf (a.any (·.uncertified)) "While certification missing"],
   [traceIf (after b.certificationFailureNoticeFromBroker) "After broker notice delay"],
   [countIf early x.daysBeforeStart],[countIf (!lower) x.electedCessationDelay],
   [countIf lower x.electedCessationDelay],[traceIf true "Use information only for authorized purposes"],
   [traceIf true "Civil damages under §7431"],
   [traceIf exempt "Exempt payee"],[traceIf x.exemptOrganizationOrGovernment "Listed government or organization"],
   [traceIf x.exemptByRegulation "Regulatory exemption"],
   [traceIf x.otherFederalWithholdingRequired "Other withholding supersedes"],[traceIf x.exemptAwaitingTIN "Waiting for TIN"],
   [traceIf true "Apply definitions"],[traceIf (!x.properTinDigits) "Wrong digit count treated as missing"],
   [traceIf x.secondIncorrectNoticeInThreeYears "Validation required for correction",whenKnown x.validatedOn],
   [traceIf x.jointPayees "Use first listed payee unless regulations override"],
   [traceIf (a.any (·.reportable)) "Information-reporting payor"],[traceIf (intermediary b) "§6045(c)(1) broker"],
   [traceIf b.closestRelevantBroker "Closest contact"],[traceIf b.intermediaryIsPayor "Payor excluded as broker"],
   [traceIf b.excludedRealEstateBroker "Real estate broker excluded"],[traceIf (tradable3406 b) "Readily tradable"],
   [traceIf b.issueTraded "Exchange issue"],[traceIf b.quotedRegularlyAndNotExcepted "Dealer quotations"],
   [checkIf (x.category==.interest) "Apply §6049(d)(6) as prescribed"],
   [traceIf incorrect "Promptly forward B notice"],[traceIf (incorrect && x.furnishedOn.isSome) "Report new TIN promptly"],
   [ratioIf (a.any (fun v => v.usCents>0)) ((a.map (·.actualFederalCents)).getD 0) 100],
   [traceIf true "Apply regulations including business-day commencement periods"]]

def allBackupRows (x : BackupCheck) :=
  let a := backupAmounts x
  reportableBackupRows x a ++ underreportBackupRows x a ++ brokerBackupRows x a ++ withholdingClockRows x a

def paymentNetwork (count prior : Nat) : BackupCheck := {
  day := ⟨2025,12,5⟩,category := .thirdParty,amount := 100,requiredTINMissing := true,reportableCalifornia := true,
  earlierAggregate := prior,networkTransactionsThroughPayment := count}

def underreportedInterest : BackupCheck := {
  day := ⟨2025,11,14⟩,category := .interest,amount := 1200,reportableCalifornia := true,
  daysBeforeStart := 0,underreported := {
    filedWithOmission := true,deficiencyAssessed := true,noticesMailed := [⟨2025,1,1⟩,⟨2025,2,1⟩,⟨2025,3,1⟩,⟨2025,5,1⟩],
    payorReceived := some ⟨2025,6,1⟩,result := some ⟨.correctedAndPaid,⟨2025,10,15⟩,some ⟨2025,11,1⟩,none⟩}}

theorem both_network_tests_strict :
    (backupAmounts (paymentNetwork 200 19901)).map (·.usCents) = some 0 ∧
    (backupAmounts (paymentNetwork 201 19900)).map (·.usCents) = some 0 ∧
    (backupAmounts (paymentNetwork 201 19901)).map (fun v => (v.usCents,v.caCents)) = some (2400,700) :=
  by decide +kernel

theorem october_controls_stop :
    effectiveStop ⟨.correctedAndPaid,⟨2025,10,15⟩,none,none⟩ = ⟨2026,1,1⟩ ∧
    effectiveStop ⟨.correctedAndPaid,⟨2025,10,16⟩,none,none⟩ = ⟨2027,1,1⟩ ∧
    (backupAmounts underreportedInterest).map (fun v => (v.usCents,v.caCents)) = some (28800,0) :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
