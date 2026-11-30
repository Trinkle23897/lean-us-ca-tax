import TaxLaw.LossRecognitionFindings
import TaxLaw.SuccessorConsequences

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def courtAndAssetRows (x : LossLimitFacts) : List Finding :=
  let c := x.company
  let ok := validLimitFacts x
  let v := c.valuation
  let fund := ok && substantialInvestment v
  let proceeding := c.court
  let court := ok && proceeding.isSome
  let moved := ok && ownershipMoved c.owners
  let relief := moved && exemptInCourt c
  let sumInterest := proceeding.map (fun k => k.priorThreeYearsInterest+k.currentToChangeInterest)
  let holders := proceeding.map (fun k => equityHeldInCourt k true)
  let eligible := fun (f : CreditorStock → California.Date → Bool) =>
    court && proceeding.any (fun k => k.creditors.any (fun a => a.acquiredInSatisfactionOfDebt && f a k.filed))
  [amountIf fund (investmentReduction v),
   amountIf fund v.beforeInvestment,shareIf fund (v.beforeInvestment*v.beforeDebt) v.beforeTotal,
   instructionIf ok "Check the substantial-investment threshold immediately after change.",
   instructionIf fund "Investment assets reach one-third of total value.",
   instructionIf (ok && v.ricReitRemic) "Exempt RIC, REIT or REMIC.",
   amountIf ok v.afterInvestment,amountIf fund v.beforeDebt,
   amountIf fund v.beforeInvestment,amountIf fund v.beforeTotal,
   instructionIf ok "Replace each subsidiary meeting both 50% thresholds with its ratable underlying assets.",
   instructionIf relief "Exempt this court change from §382(a).",
   instructionIf (court && proceeding.any (·.oldCompanyUnderCourtImmediatelyBefore)) "Old loss company under court jurisdiction immediately before change.",
   instructionIf (court && holders.any dualHalf) "Former owners and qualified creditors reach both 50% thresholds by reason of those interests.",
   amountIf relief (sumInterest.getD 0) ++ instructionIf relief
     "Recompute available losses and credits without deductions for the following converted-debt interest.",
   amountIf relief ((proceeding.map (·.priorThreeYearsInterest)).getD 0),
   amountIf relief ((proceeding.map (·.currentToChangeInterest)).getD 0),
   instructionIf relief "Exclude this interest debt from §108(e)(8).",
   amountIf (moved && secondInCourt c) 0,
   instructionIf (eligible qualifiedCreditor) "Include only stock received for qualifying debt.",
   instructionIf (eligible oldDebtAtFiling) "Held at least 18 months before filing.",
   instructionIf (eligible (fun k _ => k.ordinaryBusinessSameBeneficialOwner)) "Ordinary-course debt with continuous beneficial ownership.",
   instructionIf court "Use the §368(a)(3)(A) case definition.",
   instructionIf (court && proceeding.any (·.electOut)) "Declined §382(l)(5) by effective election.",
   amountIf (court && !exemptInCourt c && proceeding.any (·.courtReorganizationOrDebtStockExchange)) (reviewedEquity c),
   instructionIf ok "Apply regulatory adjustments to alternative tax NOLs.",
   instructionIf ok "Treat predecessors and successors as one entity subject to regulations."]

def restructuringRows (x : LossLimitFacts) : List Finding :=
  let c := x.company
  let ok := validLimitFacts x
  let plan := c.treasury
  let test := ok && plan.isSome
  let protection := test && plan.any (AnnualTaxLaw.exceptRescue false)
  let blocks := plan.any (fun a => max a.highestValueMillionths a.highestVoteMillionths ≥ 500000)
  let authorized := instructionIf true
  [authorized "Treasury regulates §§382 and 383.",
   instructionIf c.owners.window.previousChange.isSome "Apply surviving limits from prior ownership changes.",
   instructionIf (ok && calendarDays381 x.measured < 365 && !x.full52WeekYear)
      "Prorate the ordinary amount using 365 days under Reg. §1.382-5(c).",
   authorized "Adjust for avoidance through related parties, pass-throughs or intermediaries.",
   authorized "Apply single-corporation public group rules.",
   authorized "Adjust §1563(a) groups at 50%, omitting (a)(4), to prevent omission or duplication.",
   instructionIf (protection && ownershipMoved c.owners) "Treasury restructuring exemption.",
   instructionIf (test && plan.any (·.thisChangeUnderRequiredTreasuryPlan)) "Required Treasury loan or credit plan under EESA.",
   instructionIf (test && plan.any (·.intendedWorkforceAndSupplierRationalization)) "Qualifying manufacturing workforce and supplier purpose.",
   instructionIf test "A later change must qualify independently.",
   instructionIf (test && blocks) "A nonexempt person or group reaches half of vote or value and blocks the exemption.",
   instructionIf test "Aggregate related persons and exclude eligible §501(c)(9) associations.",
   instructionIf test "Combined holders include the following groups.",
   instructionIf test "Relationships under §267(b) or §707(b).",
   instructionIf test "Persons acting in concert."]

def stateChangeRows (x : LossLimitFacts) : List Finding :=
  let study := appliedRestriction x true
  [instructionIf true "California excludes the §382(n) restructuring exception." ++ optionalAmount study.join ++
     reviewIf study.isNone "Check ownership history and state loss facts.",
   instructionIf true "Exclude §382(d)(3) business-interest carryforwards.",
   instructionIf (study.isSome && !lossCorporateStatus x true)
     "Interest alone cannot create California loss status. Test §383 separately." ++
     instructionIf (study.isSome && lossCorporateStatus x true) "Independent loss status survives exclusion of the TCJA amendment."]

inductive LossChangeQuestion where
  | limited382 (x : LossLimitFacts)
  | california24459 (x : LossLimitFacts)
  | california17323 (x : LossLimitFacts)
  | bank24458 (x : EntityIncomeLaw.NoticeChange)
  | discharge24472 (taxableYear : EnterpriseLaw.MeasuringYear) (day : California.Date)
  deriving Repr, ToJson, FromJson
def annualChangePlan : LossChangeQuestion → Plan Effect
  | .limited382 x => ⟨"US:382",changeAndRateRows x ++ shiftFindings x ++ recognizedRows382 x ++
      windowAndHolderRows x ++ attributionRows382 x ++ courtAndAssetRows x ++ restructuringRows x⟩
  | .california24459 x => ⟨"24459",stateChangeRows x⟩
  | .california17323 x => ⟨"17323",stateChangeRows x⟩
  | .bank24458 x => ⟨"24458",[instructionIf (EntityIncomeLaw.disregardedBankNotice x)
      "Disregard IRS Notice 2008-83 for any Part 11 ownership change."]⟩
  | .discharge24472 year day =>
      let dates := EntityIncomeLaw.dischargeRule (year.begins,day)
      let ok := dates.isSome && EnterpriseLaw.annualPeriod year && day.stamp ≤ year.ends.stamp
      ⟨"24472",[instructionIf (ok && dates == some true)
        "Apply the 1993 §13226 amendments for this discharge and taxable year." ++
        reviewIf (!ok) "Confirm taxable period containing the discharge."]⟩
abbrev changesAndLossesRule := readPlan annualChangePlan
theorem changesAndLosses_cases (k : String) (q : LossChangeQuestion) (v : Judgments Effect) :
    resolve (changesAndLossesRule k) q = some v ↔ permits (changesAndLossesRule k) q v :=
  prescribed_effect _ _ _
theorem interest_excluded_both_parts (x : LossLimitFacts) :
    (annualChangePlan (.california24459 x)).rows = (annualChangePlan (.california17323 x)).rows := rfl
end TaxLaw.CorporateEarningsLaw
