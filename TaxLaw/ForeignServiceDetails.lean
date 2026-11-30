import TaxLaw.ForeignElectionTaxWorksheet

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def servicesAbroadRows (x : EarnedAbroad) : List Finding :=
  let p := x.period
  let t := formEntries x
  let r := overseasAmounts x
  let valid := r.isSome
  let a := r.getD (International.lines2555 t)
  let days := t.worker.qualifyingDays2025
  let pay := t.worker.foreignWagesInPeriod
  let blocked := barredTravel p
  let amounts := fun (f : OverseasPay → Bool) => ((x.payments.filter f).map (·.amount)).sum
  let omitted := fun kind => amountIf valid (amounts (·.source == kind))
  let n := amountIf valid
  let note := instructionIf
  let home := valid && t.housing.chose
  let cost := amountIf home
  let space := pay-a.housingExcluded-a.earnedExcluded
  let separate := x.housing.any (·.familyAbodeUnderAdverseConditions)
  let daysAway := (p.departed.map waiverDays).getD 0
  let escaped := valid && !Foreign.meets (ordinary911 p) && daysAway > 0
  -- §911(a) and (b)
  [n a.netExcluded ++ reviewIf (!valid) "Check tax home, day counts, elections, receipts and housing allocation.",
   n (a.earnedExcluded+x.priorYearAdditionalEligibleExclusion),
   cost a.housingExcluded,
   countIf valid x.payments.length,
   n pay,
   n ((x.payments.map (·.amount)).sum-pay-foreignPayOf x 2024 (fun _ => true)),
   omitted .pension,omitted .government,omitted .plans402b403c,
   n (amounts (·.serviceYear < 2024)),
   n (Foreign.limit days),
   n x.priorYearAdditionalEligibleExclusion ++
     note (x.priorYearAdditionalEligibleExclusion > 0) "Use service-year capacity and attach the prior-year computation at line 45.",
   note x.marriedSeparateOrCommunityEarnings "Apply one exclusion limit by earner before community allocation.",
   n 80000,n 130000,n 80000,n 50000,n 130000,
   -- §911(c)
   cost t.eligiblePaidExpenses,cost a.housingCost,cost (min t.eligiblePaidExpenses a.expenseLimit),
   cost a.baseAmount,ratioIf home 16 100,countIf home days,
   cost a.expenseLimit,ratioIf (home && x.localityExpenseLimit.isNone) 30 100,countIf home days,
   optionalAmount x.localityExpenseLimit,
   cost t.eligiblePaidExpenses,
   cost (approvedExpenses x (fun c => c.kind == .utilitiesOtherThanPhone || c.kind == .insurance)),
   cost (((x.housing.filter (·.kind == .interestTaxOr216)).map (·.amount)).sum),
   cost (x.housing.map (·.lavishOrExtravagantPortion)).sum,
   cost (approvedExpenses x (·.closestAbode)),
   note (home && separate) "Additional foreign family home because of adverse living conditions.",
   note (home && separate) "Disregard co-residence for this household.",
   cost (approvedExpenses x (fun c => !c.closestAbode && c.familyAbodeUnderAdverseConditions)),
   cost a.currentDeducted,cost space,cost pay,cost (a.housingExcluded+a.earnedExcluded),
   cost a.nextYearOnly ++ cost a.pastDeducted ++ cost a.expiresUnused,
   cost (space-a.currentDeducted),cost space,cost a.currentDeducted,cost t.employerProvided,cost pay,
   -- §911(d)
   countIf valid days,
   note (days > 0) "Qualifying foreign tax home and residence, presence or authorized waiver.",
   note (days > 0 && Foreign.meets (bonaFide911 p)) "Bona fide residence includes an entire tax year.",
   countIf (days > 0 && Foreign.meets (physical911 p)) (p.fullForeignDays12-(if blocked then p.blockedFullDays12 else 0)),
   n pay ++ omitted .companyProfit,
   n (foreignPayOf x 2025 (·.source == .mixedBusiness)),
   note (hasForeignTaxHome p) "Apply §162(a)(2) and U.S. abode restriction, including designated combat-zone exception.",
   note escaped "Early departure waiver.",
   optionalDate (p.departed.map (·.arrived)),optionalDate (p.departed.map (·.left)),
   optionalDate (p.departed.map (fun d => waiverBegins d.area)),
   note escaped "Ordinary duration test unmet.",
   note (p.departed.any (·.departureCausedByConditionsAndExpectedToQualify)) "Reasonable expectation except for adverse conditions.",
   countIf escaped days,
   note (disclaimedResidence p) "Residence disqualification.",
   note p.submittedForeignNonresidenceStatement "Nonresidence asserted.",
   note p.relievedAsNonresidentThere "Foreign income tax as a resident does not apply there.",
   note (disclaimedResidence p) "Check physical presence independently.",
   n x.expensesAttributable44 ++ n x.allocableForeignTaxToExcludedIncome,
   n (a.earnedExcluded+a.housingExcluded+a.currentDeducted),
   note blocked "Restrictions cover the period of violation.",
   amountIf blocked (amounts (·.prohibitedPeriod)),
   amountIf blocked (((x.housing.filter (·.prohibitedPeriod)).map (·.amount)).sum),
   countIf blocked p.prohibitedPeriodDays2025,
   note p.prohibitoryTravelRegulationsApply "Applicable travel restrictions.",
   note p.prohibitoryTravelRegulationsApply "TWEA or IEEPA authority.",
   note p.prohibitoryTravelRegulationsApply "General travel-related transaction prohibition.",
   note p.noTravelViolation "The individual's activities are permitted.",
   note valid "Apply filing and spousal regulations.",
   note x.marriedSeparateOrCommunityEarnings "Compute eligibility separately for spouses.",
   note x.marriedSeparateOrCommunityEarnings "Verify housing allocations and separate returns.",
   -- §911(e)
   note (x.servicesElection.chose || x.housingElection.chose) "Each election continues until revoked.",
   reviewIf (!International.ready x.servicesElection || !International.ready x.housingElection)
     "Permission required to elect again before the sixth year following revocation."] ++ worksheet2555 x
end TaxLaw.CorporateEarningsLaw
