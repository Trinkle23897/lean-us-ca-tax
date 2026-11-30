import TaxLaw.CompanyPeriodFindings

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

structure StatePeriod where
  year : StateDepositYear
  period : DepositPeriod
  returnFiled : Bool
  deriving Repr, FromJson, ToJson
def assessedQuarter (x : StatePeriod) :=
  (stateDepositAccount x.year).bind (fun y => y.payments.installments[x.period.n.val]?)
def stateExemption (x : StatePeriod) :=
  (stateDepositAccount x.year).bind (fun y => y.periodicExceptions[x.period.n.val]?)
def incompleteStatePeriod (x : StatePeriod) :=
  reviewIf (x.year.current.subjectPart11Or23731 && (stateDepositAccount x.year).isNone)
    "Verify calendar, predecessor tests, QSub dates, methods, payment records and any additional waivers."
def liabilityCA19142 (x : StatePeriod) : List Finding :=
  let year := stateDepositAccount x.year
  let pi := assessedQuarter x
  let law := Advance.part x.year.relief.increasedUnderpaymentFromLawChapteredAndOperative2025 x.period.n
  [optionalCents (year.map (·.payments.estimatedPenaltyCents)) ++
      instructionIf year.isSome "Use §19521 on each unexcused principal until payment or the cutoff." ++ incompleteStatePeriod x,
   optionalCents (pi.map (fun r => min law r.shortfallCents)),
   instructionIf year.isSome "Chaptered-and-operative relief applies to penalties imposed from January 1, 2005."]
def partOne5806 (x : StatePeriod) : List Finding :=
  let p := assessedQuarter x
  let principal := p.map (·.requiredCents)
  [optionalCents (p.map (·.shortfallCents)) ++ incompleteStatePeriod x,
   optionalCents (principal.filter (fun _ => x.returnFiled)),
   optionalCents (principal.filter (fun _ => !x.returnFiled)),
   optionalCents (p.map (·.appliedTimelyCents)),
   instructionIf p.isSome "Apply the percentage of tax for the taxable year.",
   instructionIf p.isSome "The 95% percentage governed taxable years before 1998.",
   instructionIf p.isSome "Use 100% for 2025."]
def statePeriodRows (x : StatePeriod) : List Finding :=
  let p := assessedQuarter x
  [chargedDates p ++ incompleteStatePeriod x,
   dateIf p.isSome (interestEnds true x.year.category),
   instructionIf p.isSome "On an installment date, apply only the excess over the current installment to old arrears." ++
     optionalCents (p.map (·.unpaidAfterReceiptsCents))]
def safeAmountRows (x : StatePeriod) : List Finding :=
  let a := stateDepositAccount x.year
  let k := x.period.n
  let e := stateExemption x
  let tax := e.bind (·.projection.annual)
  let t : EstimateRegime := ⟨true,x.year.category,x.year.financial,(a.map (·.parentAndSubMinimum)).getD 0⟩
  let method := x.year.account.methods.annual
  let history := pastOnState x.year
  let large := a.any (·.largeCompany)
  let allowed := history.any Advance.priorAllowed
  let target := e.bind (·.priorTargetCents)
  let exempt := Advance.charity t.kind && tax.isSome
  let standard := exempt && method.any (fun n => n.choice == .standard)
  let reits := if tax.isSome then method.bind (fun m => m.periods[k.val]?) else none
  let withholding := a.any (fun r => r.fullTaxWithheld || r.netFullySubjectToWithholdingAndMinimumMet)
  let pass := withholding || e.any (fun s => s.priorExceptionMet || s.annualizedExceptionMet)
  [amountIf pass 0 ++ optionalCents (e.map (·.cumulativePaidCents)) ++ incompleteStatePeriod x,
   optionalAmount ((history.filter (fun _ => a.isSome && allowed)).map (·.annualLiability)) ++ optionalCents target,
   instructionIf large "Prior tax requires timely first installment and second-installment recapture.",
   optionalCents (target.filter (fun _ => large && k == 0)),
   optionalCents (target.filter (fun _ => large && k == 1)),
   optionalCents (tax.map (·.cumulativeTargetCents))] ++
  standardProjectionRows t method ++ alternativeProjectionRows t method ++
  [instructionIf method.isSome "Elections apply from 1997.",
   exactIncome (tax.map (·.incomeNumeratorDenominator)),
   balanceIf tax.isSome (12*((tax.map (·.periodIncome)).getD 0)),
   monthsIf tax.isSome ((tax.map (·.throughMonth)).getD 0),
   exactIncome (tax.map (·.adjustedBooksOrAMTI)),
   instructionIf exempt "Include unrelated business taxable income.",
   monthsIf standard 2,monthsIf standard 4,monthsIf standard 7,monthsIf standard 10,
   amountIf (a.any (·.fullTaxWithheld)) 0 ++ optionalCents (a.map (·.withheldCents)),
   amountIf (a.any (·.netFullySubjectToWithholdingAndMinimumMet)) 0,
   instructionIf large "At least $1 million of California taxable income before NOL in a testing year, including predecessors.",
   instructionIf a.isSome "Test the three immediately preceding taxable years."] ++
  reitTimingRows reits ++ [instructionIf reits.isSome "Post-2000 deadlines use attribution under §§856(d)(5) and 856(l)(3)(B)."]
def seasonalCARows (x : StatePeriod) : List Finding :=
  let e := stateExemption x
  let result := e.bind (·.projection.seasonal)
  let season := x.year.account.methods.seasonal
  [amountIf (e.any (·.seasonalExceptionMet)) 0 ++ incompleteStatePeriod x,
   optionalCents (result.map (·.cumulativeTargetCents))] ++ seasonBasisRows result ++
  [sixMonthsFinding season,
   instructionIf season.isSome "FTB may prescribe special base periods for reorganizations, new firms or similar circumstances."]

inductive FTBPaymentCase where
  | addition19142 (x : StatePeriod) | measured19144 (x : StatePeriod) | cutoff19145 (x : StatePeriod)
  | safe19147 (x : StatePeriod) | seasonal19148 (x : StatePeriod)
  | limited19149 (x : StatePeriod) | revoked19151 (x : StatePeriod)
  deriving Repr, FromJson, ToJson
def stateRiskPlan : FTBPaymentCase → Plan Effect
  | .addition19142 x => ⟨"19142",liabilityCA19142 x⟩
  | .measured19144 x => ⟨"19144",partOne5806 x⟩
  | .cutoff19145 x => ⟨"19145",statePeriodRows x⟩
  | .safe19147 x => ⟨"19147",safeAmountRows x⟩
  | .seasonal19148 x => ⟨"19148",seasonalCARows x⟩
  | .limited19149 x =>
    let p := stateDepositAccount x.year
    ⟨"19149",[optionalAmount ((p.filter (·.minimumOnly19149)).map (·.parentAndSubMinimum)) ++ incompleteStatePeriod x,
      instructionIf (p.any (·.largeCompany)) "The minimum-only penalty basis is unavailable."]⟩
  | .revoked19151 x =>
    let p := stateDepositAccount x.year
    let event := x.year.relief.retroactiveRevocation23731
    ⟨"19151",[amountIf (p.any (·.revocationWithoutNotice)) 0 ++ incompleteStatePeriod x ++
      instructionIf (p.isSome && event.any (fun r => !revocationExcuses r))
        "Notice of estimated payment liability defeats revocation relief. An IRS denial or revocation normally supplies notice."]⟩
abbrev companyEstimateRiskRule := readPlan stateRiskPlan
theorem companyEstimateRisk_cases (key : String) (x : FTBPaymentCase) (v : Judgments Effect) :
    resolve (companyEstimateRiskRule key) x = some v ↔ permits (companyEstimateRiskRule key) x v :=
  prescribed_effect _ _ _

def stateFirst (a : StateDepositYear) := StatePeriod.mk a .first true
def seasonalCAQuarter (shift : Nat) : StatePeriod :=
  let x := twoStatePayments false 176800 0
  let s := {x.account with past := noPastEstimate,methods := {seasonal := some (halfYearTrade shift)}}
  stateFirst {x with current := {x.current with netLiabilityBeforeSubs := 8840},account := s}
def exemptAfterNotice (aware : Bool) :=
  let x := twoStatePayments false 0 0
  stateFirst {x with category := .exempt511,current := {x.current with parentMinimum := 0},
                     relief := {retroactiveRevocation23731 := some ⟨false,aware,false⟩}}
def subjectToWithholding (paidFirst : Nat) :=
  let state := twoStatePayments false paidFirst 20000
  {state with relief := {withheld18662IDs := [2],netIncomeAndPortionWithheld := some (100000,100000)}}
theorem revocation_and_withholding :
    firstStateRisk (exemptAfterNotice false).year = some 0 ∧
    firstStateRisk (exemptAfterNotice true).year = some 300000 ∧
    firstStateRisk (subjectToWithholding 80000) = some 0 ∧
    firstStateRisk (subjectToWithholding 79999) = some 220001 := by decide +kernel
set_option maxRecDepth 100000 in
theorem seasonal_threshold_is_inclusive :
    firstStateRisk (seasonalCAQuarter 0).year = some 0 ∧
    firstStateRisk (seasonalCAQuarter 1).year = some 88400 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
