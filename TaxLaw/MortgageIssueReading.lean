import TaxLaw.HomeCreditsOnReturn

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

structure CreditOnHome where
  issue : QualifiedMortgageIssue
  earlier : EarlierMortgage
  available26AfterPriority : Nat
  deriving Repr, ToJson, FromJson

def mortgageIssueRows (q : CreditOnHome) : CreditRows :=
  let x := q.issue
  let claim := mortgageAward x
  let ok := claim.isSome
  let amount := claim.getD 0
  let spent := applyMortgageRoom amount q.earlier q.available26AfterPriority
  let valid := (originalMCC x).any PersonalCredit.permitted
  let p := x.plan
  let b := x.borrower
  let v := x.volume
  let reports := FinancingLaw.nonperformance x.lender
  let amountRate := FinancingLaw.weightedCertificates v
  let excess := FinancingLaw.excessCredit v
  let correction := match FinancingLaw.relief25 v with
    | .reduce .. => true
    | _ => false
  let window := x.issued.stamp ≤ 20251231 && coverageEnd x ≥ 20250101
  let certificate := (x.replacement.map (·.actualDuringYear))
  let interest := (certificate.map (·.interestOnRemainingCertifiedAmount)).getD (originalInterest x)
  let rate := (certificate.map (·.rateBps)).getD x.rateBps
  let purchase := x.purpose == .purchase
  let improvement := x.purpose == .improvement
  let restoration := x.purpose == .rehabilitation
  let notice := p.daysFromRequiredNoticeToIssuance ≥ 90
  let tested := p.modifiedTests143AfterCures
  let submitted := x.lender.makesCertifiedLoan
  [[money ok spent.uses,requireReview (!ok) "Verify program volume, schedule, borrower facts and interest allocation"],
   [rateWhen ok rate],
   [money valid interest],
   [money (rate > 2000) 2000],
   [fractional (rate > 2000) (2000*x.shareInHomeBps) 10000],
   [note valid "Debt and rate specified on eligible certificate"],
   [rateWhen valid rate],
   [money valid ((x.replacement.map (·.newCertified)).getD x.certified)],
   [countWhen valid b.incurredYear],
   [note purchase "Principal residence acquisition"],
   [note improvement "Qualifying improvement under §143(k)(4)"],
   [note restoration "Qualifying rehabilitation under §143(k)(5)"],
   [money valid x.certified],
   [note true "Test both certificate and program"],
   [note valid "Qualified mortgage credit certificate"],
   [note p.eligibleStateOrPoliticalIssuer "State or political subdivision issuer"],
   [note (purchase || improvement || restoration) "Qualifying principal residence purpose"],
   [note b.correctlySpecifiedIssuedDebtAndResidenceUse "Correctly stated terms"],
   [rateWhen valid x.rateBps],
   [money valid x.certified],
   [note valid "Prescribed form confirmed"],
   [note (FinancingLaw.announcedPlan p) "Program election, financing and notice tests met"],
   [countWhen p.eligibleStateOrPoliticalIssuer b.electionYear],
   [money p.electionToForegoCapacity v.bondDollarsNotIssued],
   [note tested "Modified §143 requirements met after applicable cures"],
   [note tested "Verify residence tests"],
   [rateWhen tested (if x.mix.approvedPlan then 9500 else 10000)],
   [note tested "Check §143(e) acquisition cost"],
   [note tested "Check §143(f) area and family income"],
   [fractional tested x.mix.weightedTarget 10000],
   [note tested "Apply §143(i)(1)"],
   [note p.excludesMortgageAndVeteransBondFinancing "Exclude mortgage and veteran bond financing"],
   [note p.lenderAndTransferRestrictionsAsRegulated "Program respects lender choice"],
   [note p.lenderAndTransferRestrictionsAsRegulated "Apply transfer restrictions"],
   [requireReview (p.developmentBlock && !p.requiresDeveloperPriceAssuranceToBoth)
     "Require developer to certify unchanged price to buyer and issuer"],
   [note tested "Apply verification and reasonable compliance rules under §143(a)(2)(B) and (C)"],
   [note valid "Use adjusted bond tests"],
   [note true "Each program is a separate issue"],
   [fractional valid (x.certified*x.rateBps) 10000],
   [money valid x.certified],
   [rateWhen valid x.rateBps],
   [fractional valid amountRate 10000],
   [rateWhen (!x.mix.approvedPlan) 10000],
   [rateWhen x.mix.approvedPlan 9500],
   [note true "Rate and aggregate limitations"],
   [note (1000 ≤ x.rateBps && x.rateBps ≤ 5000) "Rate between 10% and 50% inclusive"],
   [fractional true amountRate 10000],
   [money true x.certified],
   [rateWhen true x.rateBps],
   [fractional true v.bondDollarsNotIssued 4],
   [money true v.bondDollarsNotIssued],
   [note true "Apply personal limit and certificate terms"],
   [money ok (amount-q.available26AfterPriority),countWhen ok 3],
   [money ok (spent.uses-min amount q.available26AfterPriority)],
   [money ok amount,note ok "Current credit reduces otherwise deductible federal interest before the limit"],
   [money ok spent.expires,money ok spent.remaining2023To25.sum,note ok "Oldest eligible carry next"],
   [money ok q.available26AfterPriority,note ok "Apply §26 after other personal credits except §§23 and 25D"],
   [note b.borrowerTestsMet "Borrower meets actual tests",
    note b.permissiblePenaltyOfPerjuryCertification "Permissible certification under penalty of perjury"],
   [note window "Only interest in the covered period counts"],
   [clause x.issued.valid False (CreditEffect.date x.issued)],
   [countWhen window (coverageEnd x),note window "Last date in covered 2025 period"],
   [countWhen x.revoked?.isSome ((x.revoked?.map (·.stamp)).getD 0)],
   [countWhen x.changedResidence?.isSome ((x.changedResidence?.map (·.stamp)).getD 0)],
   [countWhen true (b.electionYear+2),money (b.incurredYear > b.electionYear+2) 0],
   [requireReview reports.2.2 "Notify the Secretary of revocation"],
   [money (ok && x.replacement.isSome) amount,note x.replacement.isSome "Compare the original annual scheduled credit"],
   [countWhen true p.daysFromRequiredNoticeToIssuance,requireReview (!notice) "Confirm ninety days of reasonable public notice"],
   [note notice "Publish eligibility conditions"],
   [note notice "Publish methods of issuance"],
   [note notice "Publish required additional facts"],
   [money b.creditorRelated 0],
   [note true "Use principal residence under §121"],
   [note restoration "Use rehabilitation definition under §143(k)(5)(B)"],
   [note improvement "Use §143(k)(4) home improvement definition"],
   [note p.excludesMortgageAndVeteransBondFinancing "Use §143(a)(1) and (b)(1) bond definitions"],
   [note (x.manufacturedHome?.any FinancingLaw.manufactured) "Fixed-location manufactured home qualifies for §25"],
   [countWhen correction (v.yearOfCorrectionDetermination+1),fractional correction (5*excess) 10000],
   [fractional correction (4*excess) 10000],
   [fractional true excess 10000],
   [fractional true amountRate 10000],
   [fractional true (min amountRate (2500*v.bondDollarsNotIssued)) 10000],
   [countWhen true v.certifiedAmountsAndRatesBps.length,fractional true amountRate 10000],
   [note (correction && v.causingHomeRuleCity?.isSome) "Charge the responsible home rule city",
    note (correction && v.causingHomeRuleCity?.isNone) "Charge the rest of the state"],
   [note v.conformingCertificationProgram "Apply qualifying certification program instead"],
   [note v.reasonableCauseWaiver "Review terms of reasonable-cause waiver"],
   [requireReview reports.1 "Missing or deficient certified-loan report"],
   [note submitted "Report recipient identification"],
   [note submitted "Report issuing authority, date, amount and rate"],
   [note submitted "Include required regulatory information"],
   [requireReview reports.2.1 "Missing or deficient certificate issuer report"],
   [note true "Implement by regulation and authorize reasonable cost recovery"],
   [note true "Secretary may contract for administrative services"],
   [note x.changedResidence?.isSome "Check §143(m) and Form 8828 for subsidy recapture on disposition"]]

def mortgagePenaltyRows (x : FinancingLaw.Defaults25) : CreditRows :=
  let a := FinancingLaw.punish6709 x
  let v := a.getD ⟨0,0,0,0⟩
  let n := x.materialVerifiedWrittenMisstatementsUnderPerjuryNegligentMccCount
  [[note (n > 0) "Negligent certificate statements"],
   [countWhen a.isSome (n+x.suchFraudulentMccCount)],
   [countWhen a.isSome n],
   [money a.isSome v.negligent],
   [money a.isSome v.fraudAdditionalToCriminalSanctions],
   [money a.isSome v.lender,money a.isSome v.issuer,
    requireReview a.isNone "Check reasonable-cause counts per required report"],
   [note true "Use certificates under §25(c)"]]

def mortgageDefaults : FinancingLaw.Defaults25 := ⟨2,1,14,2,14,2⟩
theorem distinct_reporting_caps :
    FinancingLaw.punish6709 mortgageDefaults = some ⟨2000,10000,2400,2000⟩ ∧
    FinancingLaw.punish6709 {mortgageDefaults with issuerFailuresExcusedReasonableAndNotWilful := 15} = none :=
  by decide +kernel

inductive MortgageQuery where
  | holder (x : CreditOnHome)
  | violations (x : FinancingLaw.Defaults25)
  deriving Repr, ToJson, FromJson

def mortgageIssuePlan : MortgageQuery → Plan CreditEffect
  | .holder x => ⟨"US:25",mortgageIssueRows x⟩
  | .violations x => ⟨"US:6709",mortgagePenaltyRows x⟩

abbrev creditsOnHomesRule := readPlan mortgageIssuePlan
theorem creditsOnHomes_cases (k : String) (x : MortgageQuery) (a : Judgments CreditEffect) :
    resolve (creditsOnHomesRule k) x = some a ↔ permits (creditsOnHomesRule k) x a :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
