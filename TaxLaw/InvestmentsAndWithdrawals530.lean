import TaxLaw.FundingAChildAccount

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

def opening530 (x : AccountMovements) : List EstimateLine :=
  let q := x.opening
  let held := held530 x
  let s := q.createdBySecretary
  let g := growthYear x
  let under := decide (q.ageYearEnd<18)
  let elected := q.secretaryElectionOnSufficientInformationNoPriorPrivate ||
                 q.prescribedPrivateElectionNoPriorSecretary
  let person := under && q.ssn24h7BeforeElection && elected
  let successor := q.usOrganizedFundedByQualifiedFullRollover
  let special := q.instrumentEnforcesContributionDistributionInvestmentRules
  let f := x.investment
  let compatible := ProtectedLaw.eligibleIndex f
  let specialIndex := !f.industryOrSectorIndex &&
      (f.standardPoor500 || (f.primarilyUSEquities && f.regulatedFuturesTradedOnQualifiedBoard))
  [taxLine held "Apply section 408(a) subject to section 530A",
   taxLine true "Test account, beneficiary and investment requirements",taxLine held "Designated IRA",
   taxLine (s || successor) "Original or successor account",
   taxLine (s && person && held) "Secretary created exclusive-benefit account",
   taxLine (successor && held) "Qualified successor IRA",
   taxLine (under && successor) "US organization for beneficiary under 18",
   taxLine successor "Funded by qualified rollover",
   taxLine q.designatedAsPrescribedAtCreation "Designated at creation",
   taxLine special "Written controls", taxLine special "Enforce acceptance limits",
   quarterDate held ⟨2026,7,4⟩ ++ taxLine (held && x.day.stamp<20260704) "Reject early deposit",
   baseLine (countMinors x).isSome (annualChildCap x),taxLine g "Distribution exceptions only",
   taxLine (g && !compatible) "Ineligible growth-period asset",
   taxLine person "Eligible individual",numbers under q.ageYearEnd,
   taxLine q.ssn24h7BeforeElection "SSN issued before election",taxLine elected "Initial election",
   taxLine q.secretaryElectionOnSufficientInformationNoPriorPrivate "Secretary election",
   taxLine q.prescribedPrivateElectionNoPriorSecretary "Prescribed representative election",
   taxLine (g && compatible) "Eligible mutual fund or ETF",
   taxLine (g && f.tracksIndex && specialIndex) "Tracks qualified index",
   taxLine (g && !f.leveraged) "Unleveraged",
   [clause (g && f.expensesPerMillion≤1000) False (.rate f.expensesPerMillion 1000000)],
   taxLine (g && f.meetsSecretarysOtherCriteria) "Other prescribed criteria",
   taxLine (g && specialIndex) "Qualified index",
   taxLine (g && f.standardPoor500) "S&P 500",taxLine (g && !f.standardPoor500 && specialIndex) "Alternative index",
   taxLine (g && f.primarilyUSEquities) "Primarily US equities",
   taxLine (g && f.regulatedFuturesTradedOnQualifiedBoard) "Qualified regulated futures",
   taxLine (g && f.industryOrSectorIndex) "Bar sector-specific index",numbers held (accountAge x)]

def contribution530 (x : AccountMovements) : List EstimateLine :=
  let totals := countMinors x
  let ok := totals.isSome
  let n := totals.getD ⟨0,0,0⟩
  let limit := annualChildCap x
  let indexed := ok && x.day.year>2027
  let a := baseLine ok
  [baseLine (growthYear x) 0,a n.countedUnderAnnualLimit,
   a limit ++ a (limit-n.countedUnderAnnualLimit) ++
     taxLine (ok && n.countedUnderAnnualLimit>limit) "Excess exceeds acceptance limit",
   a (x.fullIncomingRollovers+x.qualifiedFunding+x.pilotPayment),a x.fullIncomingRollovers,
   a x.qualifiedFunding,a x.pilotPayment,baseLine indexed limit,
   [clause indexed False (.fractionalDollars (5000*x.cola.1) x.cola.2)],
   numbers indexed 2026,baseLine indexed (limit-5000),taxLine (growthYear x) "No prior-year designation"]

def recovery530 (v : Option ProtectedLaw.Deemed) :=
  match v with
  | some (.excludedAndDistributeeAdditionalTax principal tax) => some (principal,tax)
  | _ => none

def inheritedAccount (v : Option ProtectedLaw.Deemed) :=
  match v with
  | some (.ceasedBeneficiaryLastYear day amount) => some (true,day,amount)
  | some (.ceasedSuccessorYearOfDeath day amount) => some (false,day,amount)
  | _ => none

def distribution530 (x : AccountMovements) : List EstimateLine :=
  let v := eventMinor false x
  let q := countMinors x
  let account := held530 x
  let b := (q.map (·.ignoredForContractBasis)).getD 0
  let tax := recovery530 v
  let excess := tax.getD (0,0)
  let death := inheritedAccount v
  let (estate,day,amount) := death.getD (false,0,0)
  let full := v==some .rolloverExcluded
  let rollover := match x.distribution with
    | .trustee _ _ toIRA toABLE _ n => (full && toIRA,full && toABLE && accountAge x==17,n)
    | _ => (false,false,0)
  [taxLine (v==some .noDistributionAllowed) "Prohibit distribution" ++
      taxLine (account && !growthYear x) "Apply post-growth IRA provisions",
   baseLine q.isSome b,baseLine account x.qualifiedFunding,baseLine account x.pilotPayment,
   baseLine account x.excludedEmployee,baseLine rollover.1 rollover.2.2,baseLine rollover.2.1 rollover.2.2,
   numbers rollover.2.1 17,taxLine tax.isSome "Excess growth-period deposit",
   baseLine tax.isSome excess.1,baseLine tax.isSome 0,baseLine tax.isSome excess.2,
   taxLine death.isSome "Death before calendar year of age eighteen",
   taxLine death.isSome "Permit death distribution",numbers death.isSome day,baseLine death.isSome amount,
   baseLine (death.isSome && !estate) amount ++ taxLine (death.isSome && !estate) "Successor return including death",
   baseLine (death.isSome && estate) amount ++ taxLine (death.isSome && estate) "Final beneficiary return",
   baseLine rollover.1 rollover.2.2]

def stateMinor (x : AccountMovements) : List EstimateLine :=
  let on := held530 x
  let additional := ProtectedLaw.separatelySupported (x.day.year,x.establishedAdditionalTaxBaseCA)
  let n := additional.getD (0,40)
  let v := eventMinor true x
  let recovery := recovery530 v
  [taxLine on "Apply section 530A with state exceptions" ++
     taxLine (v==some .rolloverExcluded) "Rollover excluded" ++
     taxLine (v==some .noDistributionAllowed) "Distribution prohibited",
   [clause on False (.rate 1 40),clause (on && additional.isSome) False (.fractionalDollars n.1 n.2)] ++
     missingEstimate (on && additional.isNone) "530A(d)(2) specifies basis. Confirm authority and additional-tax base",
   baseLine recovery.isSome ((recovery.getD (0,0)).2),
   taxLine on "Do not import federal trustee selection",
   taxLine ((reporting530 true x).any (·.copyToFTBAsFederal)) "Copy reports to FTB at federal time and in federal manner"]

end TaxLaw.IncomeDeductionsLaw
