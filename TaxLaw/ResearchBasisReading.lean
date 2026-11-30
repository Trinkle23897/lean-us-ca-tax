import TaxLaw.ResearchCreditYear

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ExpenseLaw (QualifiedCost Inquiry)

def paidResearchRows (x : StudyYear) : CreditRows :=
  let q := x.items
  let has := fun (f : LabItem → Bool) => q.any f
  let assessed := annualLabCredit false x
  let valid := assessed.isSome
  let earned := assessed.map (·.afterCoordination.earned)
  let eligible := q.filter (fun i => ExpenseLaw.qualifiedInquiry false (componentResearch i))
  let internal := eligible.filter (fun i => i.trade || i.plannedActiveBusinessOfGroup)
  let spent := fun (f : QualifiedCost → Nat) => (internal.map (fun i => f (labCosts false i))).sum
  let inside := spent QualifiedCost.qualifyingWages + spent QualifiedCost.suppliesIncludingExempt +
    spent QualifiedCost.eligibleComputerUse
  let outside := (eligible.filter (·.trade)).map (labCosts false)
  let services := internal.flatMap LabItem.workers
  let special := fun (f : LabProvider → Bool) => has (fun i => f i.provider)
  let fixed := match x.method with
    | .simplified .. => none
    | .regular years r => (ExpenseLaw.fixedBase years).map (fun p => p*r)
  let qi := growthSpending false x
  let base := max (fixed.getD 0) (5000*qi)
  [[money valid (earned.getD 0),requireReview (!valid) "Check history, allocation, §45P and §280C elections"],
   [fractional (valid && fixed.isSome) (20*(qi*10000-base)) 1000000],
   [money valid qi],
   [fractional (valid && fixed.isSome) base 10000],
   [fractional valid (outsideQRE false x.basic) 5],
   [fractional valid (energySpending false x) 5],
   [note true "Classify expenses in this tax year"],
   [money valid qi],
   [money valid inside],
   [clause valid False (.cents ((outside.map (fun a =>
      a.contractedForThisPeriod * ExpenseLaw.portionContract false a)).sum + basicQRECents false x.basic))],
   [money valid inside],
   [money valid (spent QualifiedCost.qualifyingWages)],
   [money valid (spent QualifiedCost.suppliesIncludingExempt)],
   [money valid (spent QualifiedCost.eligibleComputerUse)],
   [money valid (internal.map (fun i => min i.computerRent i.receivedForIdenticalProperty)).sum,
    note valid "Reduce computer expense by group receipts for identical property"],
   [money valid (services.map qualifiedServices).sum],
   [money valid (services.map LabWorker.conducting).sum],
   [money valid (services.map LabWorker.directOversightAndSupport).sum],
   [money valid ((services.filter substantiallyAllWorker).map netLabPay).sum,
    note valid "Use all net wages if qualifying services account for at least 80%"],
   [note valid "Use costs of eligible tangible supplies"],
   [note valid "Exclude land and improvements"],
   [note valid "Exclude depreciable property"],
   [money valid (services.map LabWorker.pay3401OrEarned401).sum,note valid "Use §3401(a) wages"],
   [note valid "Include §401(c)(2) income of qualifying self-employed workers"],
   [money valid (services.map LabWorker.already51).sum,note valid "Remove §51 wages"],
   [rateWhen valid 6500,note valid "General third-party qualified research rate"],
   [money valid (q.map LabItem.prepaidFuture).sum,note valid "Move prepaid contract expense to performance year"],
   [rateWhen (special nonprofitLab) 7500,note (special nonprofitLab) "Multiple clients unrelated under §52"],
   [note (special (·.exemptScientific501c3or6NonFoundation)) "Qualified research consortium"],
   [note (special (·.exemptScientific501c3or6NonFoundation)) "Exempt §501(c)(3) or (6)"],
   [note (special (·.exemptScientific501c3or6NonFoundation)) "Primarily scientific research"],
   [note (special (·.exemptScientific501c3or6NonFoundation)) "Exclude private foundations"],
   [note (special approvedEnergy) "Payments to an eligible energy research provider"],
   [note (special (fun p => p.small.any eligibleVendor)) "Eligible small business"],
   [note (special (·.higherEducation3304)) "§3304(f) higher education"],
   [note (special (·.federalLab)) "Federal laboratory"],
   [rateWhen (special approvedEnergy) 10000],
   [note (special (·.small.isSome)) "Require less than 50% ownership after §318 attribution"],
   [note (special (·.small.isSome)) "Check vote and value of corporate stock"],
   [note (special (·.small.isSome)) "Check capital and profits interests for other businesses"],
   [note (special (·.small.isSome)) "Annual average of employees"],
   [note (special (fun p => p.small.any eligibleVendor)) "At most 500 in either preceding full calendar year"],
   [note (special (·.small.isSome)) "Apply §220(c)(4)(B) and (D)"],
   [note (special (·.federalLab)) "Use Stevenson-Wydler Act §4(6) definition"],
   [note (has (·.plannedActiveBusinessOfGroup)) "Principal future active business purpose qualifies in-house costs"],
   [note (has (·.plannedActiveBusinessOfGroup)) "Include planned use in taxpayer's business"],
   [note (has (·.plannedActiveBusinessOfGroup)) "Include planned use in the businesses aggregated under §41(f)(1)"]]

def regularResearchRows (x : StudyYear) : CreditRows :=
  let q := growthSpending false x
  let (period,r,h) := match x.method with
    | .regular p receipts => (some p,receipts,none)
    | .simplified a b c => (none,0,some (Research.History.mk q a b c))
  let valid := (annualLabCredit false x).isSome
  let regular := valid && period.isSome
  let alt := valid && h.isSome
  let years := (period.map (fun p => p.priorExperience.length+1)).getD 0
  let bp := (period.bind ExpenseLaw.fixedBase).getD 0
  let startup := regular && period.any ExpenseLaw.startUp
  let year := fun (k : Nat) => rateWhen (startup && years == k) bp
  let gap := h.any Research.noPrior
  let amount := (h.map (Research.asc false)).getD 0
  [[fractional regular (bp*r) 10000],
   [rateWhen regular bp],
   [money regular r,note regular "Four preceding taxable years"],
   [fractional regular (max (5000*q) (bp*r)) 10000],
   [rateWhen (regular && !startup) bp,note (regular && !startup) "1984–88 expense and gross receipt ratio"],
   [note startup "Startup rule applies"],
   [note (startup && period.any (·.firstYearWithBoth > 1983)) "First year with both is after 1983"],
   [note (startup && period.any (·.yearsWithBoth1984Through1988 < 3)) "Under three years with both"],
   [countWhen startup years],
   [rateWhen (startup && years ≤ 5) 300],
   [year 6], [year 7], [year 8], [year 9], [year 10],
   [rateWhen (startup && years > 10) bp,note (startup && years > 10) "Select five of years 5 through 10"],
   [note startup "Apply prescribed de minimis rules when counting years"],
   [rateWhen regular 1600,note regular "Maximum percentage"],
   [rateWhen regular bp,note regular "Round the percentage to the nearest basis point"],
   [rateWhen (alt && !gap) 1400,money (alt && !gap) amount],
   [note (alt && gap) "Missing QRE in at least one of the three preceding years"],
   [rateWhen (alt && gap) 600,money (alt && gap) amount],
   [note alt "Election continues unless revocation authorized"],
   [note valid "Recompute historical expenditures consistently even in closed years"],
   [note valid "Apply regulations preventing distortion of history"],
   [note regular "Use receipts net of returns and allowances. Foreign corporations include effectively connected receipts"]]

def componentResearchRows (x : StudyYear) : CreditRows :=
  let rows := x.items.map componentResearch
  let any := fun (f : Inquiry → Bool) => rows.any f
  let innovation := any (·.technologicalDiscoveryForNewOrImprovedComponent)
  let purpose := any (·.functionPerformanceReliabilityOrQuality)
  let survey := any (·.surveyManagementMarketingRoutineDataOrTesting)
  let authorized := any (fun i => i.internalUseSoftware && i.useInQualifiedResearchOrEligibleProduction)
  [[countWhen true rows.length],
   [countWhen true (rows.filter (ExpenseLaw.qualifiedInquiry false)).length],
   [note (any (fun i => i.eligibleResearchExpense && ExpenseLaw.geographic false i)) "§174A domestic spending"],
   [note innovation "Discovery of information"],
   [note innovation "Technological in nature"],
   [note innovation "New or improved business component"],
   [note (any (·.substantiallyAllElementsOfExperimentation)) "Substantially all activities are experimentation"],
   [note true "Remove excluded activity before aggregating"],
   [note true "Identify each business component"],
   [countWhen true rows.length,note true "Apply all four tests separately"],
   [note true "Product, process, software, technique, formula or invention"],
   [note (x.items.any (·.purpose == .saleLeaseLicense)) "Sale, lease or license"],
   [note (x.items.any (·.purpose == .taxpayerBusiness)) "Use in taxpayer business"],
   [note true "Separate manufacturing process, machinery and production technique"],
   [note true "Check experimentation purpose"],
   [note purpose "One or more permitted purposes"],
   [note purpose "Function is a permitted purpose"],
   [note purpose "Performance is a permitted purpose"],
   [note purpose "Reliability or quality is a permitted purpose"],
   [note (any (·.styleTasteCosmeticOrSeasonal)) "Exclude style, taste, cosmetics and seasonal design"],
   [note true "Apply all exclusions by activity"],
   [note (any (·.afterCommercialProduction)) "Exclude postcommercial activity"],
   [note (any (·.adaptsToCustomer)) "Exclude customer adaptation"],
   [note (any (·.reproducesExistingComponent)) "Exclude duplication"],
   [note survey "Exclude surveys and routine activities"],
   [note survey "Exclusion covers efficiency surveys"],
   [note survey "Exclusion covers management studies"],
   [note survey "Exclusion covers marketing, advertising and promotion"],
   [note survey "Exclusion covers routine data collection"],
   [note survey "Exclusion covers routine quality testing"],
   [note (any (·.internalUseSoftware)) "Exclude internal-use software unless an exception applies"],
   [note authorized "Qualified research use is an exception"],
   [note authorized "Eligible production process use is an exception"],
   [note (any (·.location == .foreign)) "Exclude activity outside US, Puerto Rico and US possessions"],
   [note (any (·.socialSciencesArtsOrHumanities)) "Exclude social sciences, arts and humanities"],
   [note (any (·.fundedByOthers)) "Exclude the funded portion"]]

end TaxLaw.BusinessCreditsLaw
