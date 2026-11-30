import TaxLaw.DomesticExportLedger

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
open Markets (Fraction)
inductive DISCIneligibility where
  | exempt501 | personalHolding | bank | insurer | regulatedFund | passThroughS | none
  deriving Repr, ToJson, FromJson, DecidableEq
structure CorrectiveDistribution where
  distribution : Date
  proRataAndDesignated : Bool
  amount : Nat
  reasonableFailureAndTiming : Bool
  interestDate : Option Date
  interestCents : Nat
  finalPermittedDistributionDate : Option Date := none
  deriving Repr, ToJson, FromJson
structure DomesticExporter where
  ledger : ExportTests
  incorporatedUnderStateLaw : Bool
  ineligible : DISCIneligibility
  singleClassAtAllTimes : Bool
  minimumParEveryDay : Nat
  election : Overseas.DiscElection
  priorWithTaxedOrDeferredIncome : Bool
  returnFiledAndMandatedByRegulation : Bool
  profitOnDisqualifiedReceipts : Nat
  priorMonthEnds : List Fraction
  cure : Option CorrectiveDistribution
  formedForDISC : Bool
  directParentOwnedThroughout : Fraction
  acquiredByParentThenTransferred : Option Date
  -- PHC status incorporates §992(e) where the parent acquisition governs.
  calendarContinuingAndIneligibleStatusAfterFilmRuleVerified : Bool
  deriving Repr, ToJson, FromJson
def parentFilmDate (x : DomesticExporter) : Option Date :=
  let f := x.directParentOwnedThroughout
  if x.formedForDISC && 5*f.owned ≥ 4*f.total then x.acquiredByParentThenTransferred else none
def everyAssetMonth (x : DomesticExporter) :=
  x.priorMonthEnds.length == 11 &&
  (assets993 x.ledger :: x.priorMonthEnds).all (fun p => p.valid && 10*p.owned ≥ 7*p.total)
def datedCorrection (x : DomesticExporter) : Overseas.Cure :=
  match x.cure with
  | none => ⟨false,0,true,false,false,0,0⟩
  | some c =>
    let paid := c.interestDate.any (fun d => d.valid && d.stamp ≥ c.distribution.stamp &&
      civilDay d-civilDay c.distribution < 30)
    let timely := c.finalPermittedDistributionDate.all (fun d => d.valid && c.distribution.stamp ≤ d.stamp)
    ⟨c.proRataAndDesignated && timely,c.amount,decide (c.distribution.stamp ≤ 20260915),everyAssetMonth x,
      c.reasonableFailureAndTiming,c.distribution.year-2025,if paid then c.interestCents else 0⟩
def asDomesticExporter (x : DomesticExporter) : Overseas.IC :=
  ⟨x.incorporatedUnderStateLaw,x.ineligible != .none,x.singleClassAtAllTimes,x.minimumParEveryDay,
    x.election,receipts993 x.ledger,assets993 x.ledger,x.profitOnDisqualifiedReceipts,
    (x.ledger.assets.map nonexportValue).sum,datedCorrection x,x.returnFiledAndMandatedByRegulation,
    x.priorWithTaxedOrDeferredIncome⟩
def statusOfExporter (x : DomesticExporter) : Option Overseas.Findings := do
  guard (x.calendarContinuingAndIneligibleStatusAfterFilmRuleVerified && exportTestsReady x.ledger &&
    x.directParentOwnedThroughout.valid && x.acquiredByParentThenTransferred.all (fun d => d.valid && d.year ≤ 2025) &&
    x.cure.all (fun c => c.distribution.valid && c.distribution.year > 2025))
  (Overseas.exportClass (asDomesticExporter x)).toOption
def taxExemption991 (x : DomesticExporter) : List Finding :=
  let r := statusOfExporter x
  [amountIf (r.any (·.entityExemptSubtitleA)) 0 ++ reviewIf r.isNone "Establish current DISC status."]
def election992Rows (x : DomesticExporter) : List Finding :=
  let r := statusOfExporter x
  let ok := r.isSome
  let i := asDomesticExporter x
  let d := i.election
  let c := i.payment
  let revocation := !d.firstYear && d.properRevocationDay.isSome
  let first := d.properRevocationDay.any (· ≤ 90)
  let n := amountIf ok
  let yes := fun b => instructionIf (ok && b)
  let ratio := fun (f : Fraction) => ratioIf ok f.owned f.total
  let barred := fun k => yes (x.ineligible == k) "Ineligible corporation under §992(d)."
  [yes (r.any (·.current)) "Current DISC." ++ reviewIf (!ok) "Check eligible property, cure dates, election and corporate type.",
   ratio i.receipts,ratio i.assetsEnd,amountIf i.oneClass i.minimumPar,yes (Overseas.continues d) "Election in force.",
   yes i.requiredRegulatoryTreatmentDespiteFailure "Deemed qualification by regulation.",
   yes (r.any (·.former)) "Former DISC with undistributed income.",
   countIf ok d.daysBeforeEffective ++ yes d.consentOtherTime "Other authorized election time.",
   yes d.firstYearShareholdersConsent "Initial shareholders consented.",
   yes (Overseas.continues d) "Election binds later shareholders.",
   yes revocation "Effective revocation.",yes (revocation && first) "Current year.",yes (revocation && !first) "Next year.",
   yes revocation "All succeeding years.",countIf ok d.consecutiveFailedYearsBeforeThis,
   yes (Overseas.qualifiesAfterCure i) "Receipt or asset deficiency cured.",
   amountIf (ok && !Overseas.passes95 i.receipts) i.profitOnDisqualifiedReceipts,
   amountIf (ok && !Overseas.passes95 i.assetsEnd) i.nonExportAssetFMV,n (Overseas.requiredCash i),
   n c.paid,yes c.bothFailuresReasonable "Reasonable original failure and delay.",
   centsIf ok (Overseas.cureInterestCents c) ++ centsIf ok c.interestPaidWithin30DayPeriodCents,
   dateIf (ok && x.cure.isSome && c.bySeptember15) ⟨2026,9,15⟩,ratio i.receipts,
   yes c.eachMonthEndAssets70 "Every month-end met the 70% threshold.",
   yes i.exemptPHCBankInsuranceRICorS "Disqualified company type.",
   barred .exempt501,barred .personalHolding,barred .bank,barred .insurer,barred .regulatedFund,barred .passThroughS,
   yes (parentFilmDate x).isSome "Transferred film interest.",
   yes x.formedForDISC "Formed for DISC benefits.",ratio x.directParentOwnedThroughout,optionalDate (parentFilmDate x)]
def salesCommissionCompany (stock : Nat) : DomesticExporter :=
  ⟨commissionAssets stock,true,.none,true,2500,⟨true,45,false,0,false,false,none⟩,true,false,5000,
   List.replicate 11 ⟨4,5⟩,none,true,⟨1,1⟩,none,true⟩
def paidToQualify (interestDay : Nat) : DomesticExporter :=
  {salesCommissionCompany 259999 with
    cure := some ⟨⟨2026,9,16⟩,true,15000,true,some ⟨2026,10,interestDay⟩,67500,none⟩}
theorem cure_inclusive_payment_window :
    (statusOfExporter (salesCommissionCompany 260000)).map (·.current) = some true ∧
    (statusOfExporter (salesCommissionCompany 259999)).map (·.former) = some true ∧
    (statusOfExporter (paidToQualify 15)).map (·.current) = some true ∧
    (statusOfExporter (paidToQualify 16)).map (·.current) = some false :=
  by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
