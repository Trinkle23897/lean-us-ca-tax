import TaxLaw.BehavioralServicesFund
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw
open California (Date)

def behaviorFundRows (src : String) (p : BehavioralFunding) : Plan RegionalEffect :=
  let active := behaviorFundOperative p
  let fiscal := fundingYear p
  let base := adjustmentLabel p
  let net := p.netFTBCents + p.netEDDCents
  let records := p.recordYear == base && p.taxReturns.all (fun t => t.filed.valid)
  let adjust := active && records
  let delta := serviceFundAdjustment p
  let month := adjust && net ≥ 0 && p.depositsAlreadySuspendedThisFiscalYearCents*10000 ≤ (-delta).toNat
  let januaryFirst := active && p.forMonth.year == 2025 && p.forMonth.month == 1
  let julyFirst := (⟨fiscal,7,1⟩ : Date)
  let due := (⟨fiscal,3,1⟩ : Date)
  let notice := p.financeDeterminationFinal.bind (fun date => agencyBusinessDeadline date 10 p.otherClosedDays)
  let row := regionalRow
  let units := fun (b : Bool) (n : Int) => [clause b False (regionalMoney ((n : Rat)/10000))]
  let transferOld := januaryFirst && p.previouslyOwedOrEncumberedCents ≤ p.remainingMHSAOnOperativeDayCents
  ⟨src,[
    row active "State Treasury Behavioral Health Services Fund. Estimated section 17043 receipts deposited monthly and adjusted annually.",
    row active "Controller's monthly deposit after any suspension." ++ units month (serviceFundDeposit p) ++
      [clause (active && !month) False (.review "Reconcile 102 Report net receipts, base year, return dates and amounts already suspended.")],
    [clause active False (.percent 176 100)],
    row (month && fundSuspension p > 0) "Suspend this part of the monthly deposit." ++ units month (fundSuspension p),
    row active "Net Personal Income Tax Law receipts from FTB and EDD, as reported under the prescribed 102 Report practices." ++
      [clause active False (.cents net)],
    row active "Finance determines the adjustment for the ensuing fiscal year in consultation with FTB, annually by March 1 since 2006." ++
      [clause active False (.deadline due),
       clause (active && fiscal < 2025) False (.review "Verify inherited adjustments for the transition fiscal year."),
       clause (adjust && p.financeDeterminationFinal.any (fun d => d.stamp > due.stamp)) False
         (.review "Determination after the nominal deadline.")],
    row adjust "Tax liability adjustment minus revenue adjustment." ++ units adjust delta,
    row adjust "Actual tax increase less the estimated increase." ++ units adjust (taxDifference p),
    row adjust "Section 17043 one-percent increase shown on original returns filed by the cutoff." ++
      [clause adjust False (.deadline (surtaxCutoff base)),clause adjust False (.cents (actualSurtaxForYear p))],
    row active "Applicable twelve-month calendar tax year starts two years before the fiscal year." ++
      [clause active False (.begins ⟨base,1,1⟩)],
    row adjust "Grow the previous tax estimate by 7 percent." ++ units adjust (p.precedingTaxYearEstimateCents*10700),
    row adjust "Actual fiscal transfers less estimated fiscal revenue." ++ units adjust (transferDifference p),
    row adjust "Grow previous estimated revenue by 7 percent." ++ units adjust (p.precedingFiscalYearEstimateCents*10700),
    row active "Applicable revenue fiscal year begins two fiscal years earlier." ++ [clause active False (.begins ⟨base,7,1⟩)],
    row active "Finance notifies the Legislature and Controller within ten business days after final determination." ++
      [clause (active && notice.isSome) False (.deadline (notice.getD due)),
       clause (active && p.financeDeterminationFinal.isSome && notice.isNone) False (.review "Check business-day calendar.")],
    row (adjust && fiscal ≥ 2025 && delta > 0) "Controller transfers this positive annual adjustment once from General Fund to BHS on July 1." ++
      [clause (adjust && fiscal ≥ 2025 && delta > 0) False (.deadline julyFirst)] ++ units (adjust && fiscal ≥ 2025 && delta > 0) delta,
    row (month && delta < 0) "Remaining suspension this fiscal year after the current month." ++
      units (month && delta < 0) (unpaidSuspension p - fundSuspension p),
    row januaryFirst "Transfer remaining Mental Health Services Fund money. Retain MHSA obligations on owed or encumbered money. Other money is available for BHS." ++
      [clause transferOld False (.cents p.previouslyOwedOrEncumberedCents),
       clause transferOld False (.cents (Int.ofNat (p.remainingMHSAOnOperativeDayCents-p.previouslyOwedOrEncumberedCents))),
       clause (januaryFirst && !transferOld) False (.review "Verify balance and encumbrances.")],
    row active "Operative January 1, 2025 on voter approval of MHSA amendments at the March 5, 2024 election."]⟩
end TaxLaw.StateProcedureLaw
