import TaxLaw.NoticeAndPensionRights

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EmployeePlan RetirementLaw

def electionForSurvivorRows (q : BeneficiaryOfWorker) : List Finding :=
  let f := q.form
  let a := q.notices
  let viable := survivorDatesVerified q && survivorFormAdequate q
  let before := q.preretirement
  let pre := viable && before
  let both := viable && !before
  let waiver := waiverOfSurvivor q
  let member := instructionIf (viable && !a.fullySubsidizedAndIrrevocable)
  let pr := instructionIf (pre && !a.fullySubsidizedAndIrrevocable)
  let late := !before && f.annuityStarts.stamp < a.writtenExplanation.stamp
  let t := adjustedElectionEnd q
  let signed := EmployeePlan.consent f
  let hasLoan := q.loanSecured.isSome
  let early := q.death.any (fun death => death.stamp ≤ q.firstRetirementOpportunity.stamp)
  let deathForm := instructionIf (pre && early && !q.definedContribution)
  let married := spousalYearTest q
  let anniversary := ISO.afterMonths q.marriage 12
  let cash := immediateSurvivorPayment q
  let large := q.proposedImmediatePayment > 7000
  let optional := alternativeBP f
  [reviewIf (!viable) "Resolve dates, vesting, actuarial amounts and benefit form for §401(a)(11).",
   member "Each participant retains election rights.",
   instructionIf waiver "Waiver supported for these facts.",
   ratioIf (both && waiver) optional 10000,
   member "May revoke throughout election period.",
   member "Require consent, explanation and loan safeguards.",
   instructionIf (!signed) "Waiver lacks effective spousal consent.",
   instructionIf (signed && f.consentWrittenWitnessedAcknowledged) "Written witnessed agreement acknowledging effect. Preserve beneficiary or benefit form conditions.",
   instructionIf (signed && f.representativeSatisfiedConsentUnobtainable) "Representative satisfied qualifying impossibility.",
   instructionIf (!f.sameSpouse) "Consent or excuse specific to earlier spouse.",
   dateIf both a.writtenExplanation,
   member "Explain joint and optional forms.",
   member "Explain waiver rights and effect.",
   member "Explain spouse rights.",
   member "Explain revocation rights and effect.",
   dateIf pre a.writtenExplanation,
   pr "Use latest-ending applicable explanation period.",
   pr "Plan year attaining 32 through year before attaining 35.",
   pr "Reasonable period after participation starts.",
   pr "Reasonable period ending after nonwaivable subsidy exception ends.",
   pr "Reasonable period ending after §401(a)(11) first applies.",
   pr "For separation before age 35 use reasonable post-separation period.",
   instructionIf (hasLoan && !validLoanConsent q) "Check required spouse consent for accrued benefit used as loan collateral.",
   optionalDate (q.loanConsentDate.filter (fun _ => validLoanConsent q)),
   instructionIf (hasLoan && q.loanConsentTermsMet) "Comparable consent requirements.",
   instructionIf a.fullySubsidizedAndIrrevocable "Nonwaivable fully subsidized form excepted from election and notice rules.",
   instructionIf a.fullySubsidizedAndIrrevocable "No reduced benefits or increased participant contributions.",
   dateIf waiver f.electedDate,
   countIf both 180,
   dateIf pre (startForQPSA a) ++ optionalDate (q.death.filter (fun _ => pre)),
   optionalDate (a.separation.filter (fun _ => pre && a.priorAccrualsOnly)),
   instructionIf late "Special timing provisions.",
   dateIf (late && t.isSome) (California.Statute.plusDays 30 a.writtenExplanation),
   instructionIf late "Regulatory limit on lookback may tie earliest start to termination.",
   instructionIf (t.any Prod.snd) "Consented waiver of 30-day requirement where distribution begins over seven days after explanation.",
   instructionIf both "Qualified joint form.",
   ratioIf both f.survivorBP 10000,
   instructionIf both "Actuarially equivalent to participant single life.",
   instructionIf both "Forms having same effect included.",
   instructionIf pre "Qualified preretirement survivor form.",
   instructionIf (pre && !q.definedContribution) "Survivor life annuity.",
   amountIf (pre && !q.definedContribution) q.hypotheticalDBAnnuity,
   instructionIf (pre && !early && q.death.isSome && !q.definedContribution) "Assume retirement with joint annuity day before death.",
   deathForm "Early-death hypothetical.",
   deathForm "Assume separation at death unless already separated.",
   deathForm "Survive until earliest retirement age.",
   deathForm "Retire then with immediate joint annuity.",
   deathForm "Die next day.",
   dateIf (pre && !q.definedContribution) q.firstRetirementOpportunity ++ pr "Permit payment by earliest retirement month where required.",
   optionalDate (a.separation.filter (fun z => pre && q.death.any (fun d => z.stamp < d.stamp))),
   shareIf (pre && q.definedContribution) q.vestedAssetsAfterLoan 2,
   instructionIf pre "Account for plan security interest on outstanding participant loan.",
   instructionIf (q.durationRequired && !married) "Plan may withhold spouse form for marriage duration.",
   dateIf q.durationRequired f.annuityStarts,
   optionalDate q.death,
   instructionIf married "Duration condition satisfied or waived.",
   dateIf (anniversary.stamp > f.annuityStarts.stamp && q.marriage.stamp ≤ f.annuityStarts.stamp) q.marriage,
   dateIf (q.death.any (fun d => anniversary.stamp ≤ d.stamp)) anniversary,
   instructionIf (married && q.durationRequired && anniversary.stamp > f.annuityStarts.stamp) "One year by death cures recent marriage at start.",
   optionalAmount (cash.filter (fun _ => !large)) ++ instructionIf (!large && q.cashDate.stamp > f.annuityStarts.stamp) "Written consent required after start even for small value.",
   instructionIf large "Immediate payout requires consent.",
   amountIf large q.proposedImmediatePayment,
   instructionIf q.bothOrSurvivorSignedAndConsentsEffective "Effective written consent of both or surviving spouse.",
   optionalAmount (cash.filter (fun _ => large)),
   amountIf viable q.statutoryPresentValue,
   member "Use prescribed mortality table based on §430(h)(3)(A), excluding substitute and disabled tables.",
   member "Prior month three adjusted segments unless regulations specify another date.",
   member "Month's average yields, without 24-month averaging or stabilization.",
   member "Apply joint and preretirement definitions.",
   instructionIf q.benefitNonforfeitable "Vested in any part of accrued benefit.",
   dateIf viable f.annuityStarts,
   member "First day of first payable annuity period.",
   member "For nonannuity, first day all benefit entitlement events complete.",
   member "Disability commencement only for nonauxiliary benefits.",
   dateIf viable q.firstRetirementOpportunity,
   member "Permit equitable survivor cost adjustment.",
   instructionIf (validLoanConsent q && q.loanDefaultRequiresDistribution) "Default distribution permitted despite §411(a)(11).",
   instructionIf (!q.bothOrSurvivorSignedAndConsentsEffective) "Verify comparable spouse consent requirements before relying on signature.",
   instructionIf true "Consult Labor before regulations.",
   ratioIf both optional 10000,
   instructionIf both "Survivor percentage applies for spouse's life after participant.",
   instructionIf both "Require actuarial equivalence.",
   instructionIf both "Equivalent-effect optional forms count.",
   ratioIf both f.survivorBP 10000,
   ratioIf (both && f.survivorBP < 7500) 75 100,
   ratioIf (both && f.survivorBP ≥ 7500) 50 100,
   instructionIf both "Compare survivor annuity with joint benefit during both lives."]

def retirementCash (later : Bool) : BeneficiaryOfWorker :=
  let r := survivor75 true
  let n : SurvivorNotices :=
    ⟨⟨2025,2,3⟩,true,false,false,r.annuityStarts,true,false,⟨1996,1,1⟩,true,none,false⟩
  ⟨r,n,false,true,⟨1991,6,1⟩,true,none,⟨2021,1,1⟩,true,false,7000,650,650,true,true,none,none,
   false,false,7000,7000,if later then ⟨2025,8,2⟩ else r.annuityStarts,false⟩

theorem payment_after_start_requires_both :
    immediateSurvivorPayment (retirementCash false) = some 7000 ∧
    immediateSurvivorPayment (retirementCash true) = none ∧
    immediateSurvivorPayment {(retirementCash false) with proposedImmediatePayment := 7001} = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
