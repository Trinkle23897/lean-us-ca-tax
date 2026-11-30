import TaxLaw.RehabilitationCosts

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

-- One row per normalized paragraph. Both measures include only
-- qualified realty. A §168(h) cost can support the substantial test.
def valueRehabilitation (q : RestorationClaim) : CreditRows :=
  let history := restorationHistory q
  let recognized := history.any Incentives.federalHistoric
  let annual := rehabShares q 2025
  let now := (annual.getD (0,0))
  let useful := fun (p : RestorationExpense → Bool) =>
    ((q.expenses.filter p).map RestorationExpense.amount).sum
  let original := approvedHistoric q.listing
  let (significance,national,locallyListed,statute,criteria) := match q.listing with
    | .nationalDistrict ok => (ok,true,false,false,false)
    | .localDistrict ok a b => (ok,false,true,a,b)
    | _ => (false,false,false,false,false)
  let expense := eligibleRestoration q
  let measured := measuringExpenses q
  let cost := fun (p : RestorationExpense → Bool) => money (projectKnown q) (useful p)
  [[clause annual.isSome False (.cents now.1), note true "Current member of the five annual shares under §1.47-7",
    requireReview annual.isNone "Confirm service date, selected measuring period, cost classifications, financing and use"],
   [rateWhen recognized 2000, clause (recognized && q.placed.year == 2025) False (.cents now.2),
    note recognized "Ratable share of the twenty percent credit. Full basis adjustment at service"],
   [countWhen recognized q.placed.year],
   [money recognized (expense-q.unrecoveredProgressQRE),
    requireReview (q.unrecoveredProgressQRE > expense) "Recompute §50(a)(2) excess progress recapture"],
   [note true "Use the definitions for this building including structural components"],
   [note recognized "Qualified rehabilitated building"],
   [money recognized measured],
   [note q.usedBeforeWork "Service by someone before rehabilitation began"],
   [note original "Certified historic structure"],
   [note q.depreciable "Depreciation or substitute amortization allowable"],
   [money (projectKnown q) measured, note true "Selected period ending in the tested year must strictly exceed both thresholds"],
   [money true q.adjustedBuildingBasis],
   [money true 5000],
   [clause (projectKnown q) False (.date (measuresAt q)), note true "Ignore reconstruction when dating the holding period"],
   [countWhen true (testPeriodMonths q), note q.phasedArchitecturalPlanBeforeWork "Phases planned in prior architectural plans and specifications"],
   [note true "Apply the regulatory lessee rules to the substantial test"],
   [note true "Reconstruction included"],
   [money recognized expense, note true "Capitalize qualifying costs. Remove bonus depreciation claimed under §1.168(k)-2(g)(9)"],
   [cost (fun e => e.capital168Rehabilitation && rehabRealty e.realty)],
   [cost (·.realty == .nonresidential)],
   [cost (·.realty == .residentialRental)],
   [cost (fun e => match e.realty with | .realProperty m => decide (m>150) | _ => false)],
   [cost (fun e => e.improvement && rehabRealty e.realty)],
   [note recognized "Property connected with rehabilitating this qualified building"],
   [note true "Apply exclusions to each expenditure"],
   [cost (fun e => !e.straightLineOrExceptedADS), note true "Straight-line recovery under §168(c) or (g) subject to the §168(g)(1)(B)–(C) exception"],
   [cost (·.acquisition)],
   [cost (·.enlargement)],
   [money (!q.characterCertified) 0],
   [cost (·.exemptUse168hAt50Pct), note true "Exclude expected or actual tax-exempt use with the 50% substitution"],
   [money (projectKnown q) measured, note true "Retain such expenses for the substantial rehabilitation test"],
   [cost (·.leaseTooShort168c), note true "At completion compare term excluding renewals with §168(c) recovery"],
   [note q.characterCertified "Interior certifies rehabilitation consistent with historic character of the property or district"],
   [note true "Realty and class life have their §168 meanings"],
   [note original "Historic certification covers the building and structural components"],
   [note (q.listing == .individualNational) "Listed individually in the National Register"],
   [note (significance && original) "Interior certifies significance within the registered district"],
   [note (national || (locallyListed && statute && criteria)) "Registered historic district"],
   [note national "District listed in the National Register"],
   [note locallyListed "State or local district requires both certifications"],
   [note statute "Interior certifies statutory criteria substantially achieve preservation and rehabilitation"],
   [note criteria "Interior certifies substantially all National Register listing requirements"]]

def progressRows (q : Option RestorationProgress) : CreditRows :=
  let result := q.bind constructionBase
  let active := result.isSome && q.any progressAvailable
  let self := q.any rehabilitatesDirectly
  let other := active && !self
  let carry := result.getD ⟨0,0,0⟩
  let first := (q.map rehabilitationStart).getD ⟨0,0,0⟩
  let expected := (q.map (·.expectedService)).getD ⟨0,0,0⟩
  [[money active carry.included, requireReview (q.isSome && result.isNone) "Check valid election, forecast, component dates and construction records"],
   [money (active && self) carry.included, note self "Self-rehabilitation uses year capitalized"],
   [money other carry.included, note other "Other projects use year of payment, subject to progress limit"],
   [note active "Building being rehabilitated by or for the taxpayer"],
   [countWhen active 24],
   [note (q.any (·.expectedQualifiedAtTestDate)) "Reasonably expect a qualified rehabilitated building at service"],
   [countWhen active first.year, note active "Use facts at close of the later start or election year"],
   [note active "Normally expected period of work"],
   [clause active False (.date first)],
   [clause active False (.date expected)],
   [note active "Limits on progress expenditures"],
   [note active "Components count under the following timing and cost rules"],
   [note active "Wait until irrevocably devoted to this building"],
   [note active "Count the cost properly chargeable to capital at that time"],
   [money active ((q.map (·.builderLoansInCost)).getD 0), note active "Exclude direct and indirect builder loans"],
   [money other ((q.map fun x => x.completedCostThisYear+x.unpaidLimitCarry).getD 0)],
   [note other "Carry to next year either excess pay or unused completion limit"],
   [money other carry.excessPayments],
   [money other carry.limitBalance],
   [note other "Engineering or architectural estimates or cost accounts, capped at ratable progress absent clear and convincing evidence"],
   [countWhen q.isSome ((q.map (·.firstElectionYear)).getD 0), note q.isSome "Exclude periods before first elected year"],
   [note q.isSome "Stop at the earlier of service and progress recapture"],
   [money (q.any (fun p => p.actualServiceYear.any (· ≤ 2025))) 0],
   [money (q.any (fun p => p.firstRecaptureYear.any (· ≤ 2025))) 0],
   [note q.isSome "Progress method unavailable in all subsequent years"],
   [note self "Taxpayer expected to make more than half of qualified expenditures directly"],
   [note q.isSome "Election applies from its first year forward until revocation with consent"]]

end TaxLaw.BusinessCreditsLaw
