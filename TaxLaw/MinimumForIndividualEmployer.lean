import TaxLaw.RiskOfSponsorPensions

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw

def employerFundingBP (x : CompanyPensionFunding) :=
  if x.costs.ordinaryTarget == 0 then 10000
  else 10000*netByBalances x false/x.costs.ordinaryTarget

def mandatoryInstallments (q : CompanyPensionFunding) :=
  let payable := (validatedMinimum430 q).map Prod.fst
  {q.payments with currentBase := payable.getD 0, currentFundedBP := employerFundingBP q}

def sponsorQuarterRows (x : CompanyPensionFunding) : List Finding :=
  let q := mandatoryInstallments x
  whenPlanApplies (validatedMinimum430 x).isSome (List.flatten
    [[dateIf q.firstMonth.valid (ISO.afterMonths {q.firstMonth with day := 15} 20),
      ratioIf true q.ordinaryInterestBP 10000 ++ instructionIf true "Adjust for valuation-to-payment period.",
      ratioIf q.previousShortfall (q.ordinaryInterestBP+500) 10000],
     yearlyInstallmentRows false q,shortYearQuarterRows q,
     [instructionIf true "Follow regulations for later valuation.",
      instructionIf true "Exclude legacy accelerations from required annual payment."],
     liquidityLimitRows false q,overdueLienRows false q])

def newspaperFundingRows (q : CompanyPensionFunding) : List Finding :=
  let on := pressYear q
  let applies := instructionIf on
  let y := q.costs.newspaperElectionYear
  [amountIf true q.assets.movedUnder420 ++ instructionIf true "Exclude qualified transfers.",
   applies "Alternative elected. No participant increases after April 2, 2019.",
   applies "Sponsor must qualify.",
   applies "Community newspaper plan.",
   applies "Also related newspaper publisher sponsoring on April 2, 2019.",
   countIf on (y.getD 0) ++ applies "Continuing election until Treasury consents to revocation.",
   applies "Special valuations and schedules.",
   ratioIf on 8 100,
   applies "Measure election-year accruals under valuation-date Treasury curve.",
   applies "Published daily interest-bearing Treasury maturities.",
   applies "Cancel pre-election shortfall bases and installments.",
   amountIf (y == some 2025) (companyFundingGap q),
   countIf on 30,
   applies "Legacy §430(c)(2)(D) unavailable.",
   applies "No at-risk adjustments.",
   applies "Verify statutory newspaper and control.",
   applies "Plan maintained at December 31, 2018.",
   applies "Published within eleven years ending December 20, 2019.",
   applies "Shares privately held.",
   applies "Same-family control for thirty years through December 20, 2019. At most five states of daily carrier print distribution.",
   applies "Also require local, family, trust or combined control.",
   applies "Primary residents of print or carrier state.",
   applies "Same family over required thirty years.",
   applies "Trusts solely administered by qualifying trustees.",
   applies "Permitted classes in combination.",
   applies "Newspaper requirements.",
   applies "General circulation.",
   applies "At least three print or electronic issues weekly.",
   applies "History of regular printing.",
   applies "Genuine paid subscriber list.",
   applies "Voting securities giving direct or indirect management power.",
   applies "§414(b),(c),(m),(o) group on December 20, 2019."]

def singleFunding2025Rows (x : CompanyPensionFunding) :=
  List.flatten [normalAndBaseRows x,creditBalanceRows x,valuationAndInterestRows x,
    pensionRiskRows x.costs,sponsorQuarterRows x,newspaperFundingRows x]

def sponsorHistory (prior : Nat) : CompanyPensionFunding :=
  let assets : ValuationInputs :=
    ⟨⟨2025,1,1⟩,900000,none,0,0,0,⟨500,327⟩,⟨527,506⟩,⟨540,579⟩,false,0,0,0,0,false,true⟩
  let costs : RiskAndCost :=
    ⟨1000000,100000,5000,10000,1100000,110000,8000,6900,600,600,2,2,none⟩
  ⟨assets,costs,⟨90000,30000,0,false,false,prior,40000,1000000,97000⟩,
    120000,15000,10000,3000,3000,15000,0,underpaidPlan⟩

def sponsorBenefitTest (x : CompanyPensionFunding) (r : RestrictionsOnBenefits) : Option RestrictionsOnBenefits := do
  guard ((validatedMinimum430 x).isSome && r.certificate.currentTimelyBP.isSome)
  let b := balancesLeft x.offsets
  let current := {r.current with
    assetValue := valuedAssets x.assets
    balancesRemaining := b.1+b.2
    fundingTarget := x.costs.ordinaryTarget}
  let pct ← adjustedAttainment current
  guard (some pct == r.certificate.currentTimelyBP)
  return {r with current := current}

def recentFundings : CompanyPensionFunding := sponsorHistory 840000

def sponsorPaymentRestricted : RestrictionsOnBenefits :=
  let s := lateActuary 4
  {s with current := ⟨900000,120000,1000000,0,0⟩,
          certificate := {s.certificate with currentTimelyBP := some 7800}}

theorem prior_eighty_controls_credit :
    validatedMinimum430 recentFundings = some (120000,8000) ∧
    validatedMinimum430 (sponsorHistory 839999) = none ∧
    ((sponsorBenefitTest recentFundings sponsorPaymentRestricted).bind measuredRestrictions).map Prod.fst
       = some 17600000 := by decide +kernel

theorem pension_segments_match_january_table :
    publishedSegment recentFundings.assets.firstSegment = 500 ∧
    publishedSegment recentFundings.assets.secondSegment = 527 ∧
    publishedSegment recentFundings.assets.thirdSegment = 550 := by decide +kernel

theorem third_risk_year_load_and_phase :
    let q := {recentFundings.costs with priorActualBP := 7999}
    annualRiskTarget q = 1336000 ∧ annualRiskNormal q = 103400 ∧
    annualRiskTarget {q with priorGroupDailyPeak := 500} = 1000000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
