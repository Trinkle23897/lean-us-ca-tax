import TaxLaw.CompanyBusinessTests
import TaxLaw.ContinuityOfOptionDates
import TaxLaw.OptionPriceAndLimits
import TaxLaw.PurchaseReturn

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open MinimumLaw EmployeeStock

structure RestrictedOptionUse where
  exercise : ISO.Exercise
  additional : List AddedTerm
  eachDirectSaleWouldRecognizeLoss : Bool
  otherTransfer : Option TransferFacts
  deriving Repr, FromJson, ToJson

def incentiveLots (q : RestrictedOptionUse) : Option ISO.Effects := do
  guard (additionalTerms (true,q.additional) &&
    (q.exercise.sales2025.isEmpty || q.eachDirectSaleWouldRecognizeLoss))
  (ISO.calculate q.exercise).toOption

def incentiveGrantRows (q : RestrictedOptionUse) : List Finding :=
  let x := q.exercise
  let g := x.grant
  let result := incentiveLots q
  let split := (splitGrant x).filter (fun _ => additionalTerms (true,q.additional))
  let retained := result.any (fun v => v.sales.all ISO.Disposed.qualified)
  let early := result.any (fun v => v.sales.any (fun s => !s.qualified))
  let property := q.additional.contains .property83
  let first := if g.adopted.stamp ≤ g.shareholdersApproved.stamp then g.adopted else g.shareholdersApproved
  let relatives := g.votingPowerOverTenPercentAfterAttribution
  [optionalAmount (result.map (·.exerciseAddition)) ++ reviewIf result.isNone "Check dates, arm's length, option terms and §422(d) tranches. Resolve mixed grant through EmployeeStock.divided.",
   instructionIf retained "No disqualifying sale within two years of grant or one year of transfer." ++ optionalAmount (result.map (·.heldRegularBasis)),
   instructionIf (ISO.employment x.continuousEmploymentFromGrant x.lastEmployment x.exercised x.disabled22e3) "Continuous eligible employment through lookback.",
   instructionIf (g.employmentPurpose && g.issuerAndStockInEmployerGroup) "Employment-related option for issuer-group stock.",
   instructionIf (g.planSharesAndEmployeesSpecified && (ISO.within g.adopted 12 g.shareholdersApproved || ISO.within g.shareholdersApproved 12 g.adopted)) "Approved share and employee plan.",
   dateIf (ISO.within first 120 g.granted) g.granted,
   dateIf (ISO.within g.granted 120 g.expiry) g.expiry,
   amountIf (g.strike ≥ g.grantFMV) g.strike,
   instructionIf (g.lifetimeExerciseByEmployeeOnly && g.transferableOnlyAtDeath) "Lifetime exercise only by holder. Transfer solely at death.",
   instructionIf relatives "Require special price and term.",
   instructionIf (g.optedOut || g.election83i) "Do not classify as incentive option.",
   instructionIf (g.goodFaithValuationError && !relatives) "Protect good-faith §422(b)(4) pricing. Annual-limit relief only by regulation.",
   instructionIf early "Check §422(c)(2) ceiling separately on each sale.",
   instructionIf early "Holding period failed.",
   instructionIf (early && q.eachDirectSaleWouldRecognizeLoss) "Loss would be recognized.",
   optionalAmount (result.map (fun z => (z.sales.map ISO.Disposed.wages).sum)) ++ instructionIf early "Same sale-gain ceiling limits employer's compensation deduction.",
   countIf (q.otherTransfer.any insolvency) 0,
   instructionIf split.isSome "Permitted terms preserve classification.",
   instructionIf (q.additional.contains .payWithGrantingCompanyStock) "May pay with issuer stock.",
   instructionIf (property || q.additional.contains .cashAtExercise) "May receive additional property at exercise.",
   instructionIf (q.additional.contains .consistentCondition) "Compatible condition permitted.",
   instructionIf (q.additional.contains .otherProperty) "Extra noncash property must satisfy §83.",
   ratioIf (relatives && ISO.priceTerm g) 110 100 ++ countIf relatives 5,
   countIf x.disabled22e3 12,
   amountIf true g.grantFMV ++ instructionIf true "Ignore restrictions except those never lapsing.",
   countIf split.isSome ((split.map Prod.fst).getD 0) ++ countIf split.isSome ((split.map Prod.snd).getD 0),
   amountIf split.isSome (ISO.room g.priorFirstExercisableValue),
   dateIf split.isSome g.granted]

def purchasedEmployeeLotRows (z : Lot) : List Finding :=
  let p := z.plan
  let w := splitting z
  let ok := coveredShares z
  let qual := ok && statutorySale z
  let omitted := fun (f : Omitted → Bool) => countIf true (p.excludedEmployees.filter f).length
  [centsIf ok w.compensationCents ++ reviewIf (!ok) "Check plan, single accrual year, work, sale, dates and amounts.",
   instructionIf qual "Statutory disposition or §421(d) exception.",
   instructionIf (ISO.employment p.continuousEmploymentSinceGrant p.lastEmployment z.exerciseAndTransfer false) "Continuous eligible employment through three-month lookback.",
   instructionIf (planOK p) "Employee stock purchase plan terms met.",
   instructionIf p.employedInGroupAndEligibleStockOnly "Eligible employees and issuer-group stock.",
   dateIf (ISO.within p.adopted 12 p.approved || ISO.within p.approved 12 p.adopted) p.approved,
   instructionIf (ownership p) "After grant, attributed holdings and options below 5% of vote and value in each relevant entity.",
   instructionIf (p.excludedEmployees.all EmployeeStock.permitted) "Permitted exclusions only.",
   omitted (·.employedMonths < 24),
   omitted (·.usualWeeklyMinutes ≤ 1200),
   omitted (·.usualMonthsInCalendarYear ≤ 5),
   omitted (·.highlyCompensated414q),
   instructionIf p.equalRightsExceptPermittedFormulas "Equal rights subject to uniform pay formulas and purchase maxima.",
   centsIf (priceOK p z) z.pricePaidCents,
   shareIf true (85*p.grantValueCents) 10000,
   shareIf true (85*z.exerciseFMVCents) 10000,
   dateIf (planOK p) p.expiration,
   countIf p.fiveYearTermsAtLeast85PercentOfExercise 60,
   countIf (!p.fiveYearTermsAtLeast85PercentOfExercise) 27,
   centsIf (p.blocksFivePercentAndLimitsAccrual && p.peakAnnualGrantValueAccruingAllPlansCents ≤ 2500000) p.peakAnnualGrantValueAccruingAllPlansCents,
   instructionIf true "Accrue each right on first exercisability.",
   amountIf true 25000 ++ instructionIf true "Limit grant-date value per outstanding calendar year at option's rate.",
   instructionIf p.accruedRightsCarriedToOtherOption "No accrual carryover to another option.",
   instructionIf p.nontransferableExceptDeathExclusiveLifetimeExercise "Lifetime holder exercise only. Death transfers permitted.",
   instructionIf true "Include offering terms for §423(b)(3) through (9).",
   centsIf qual w.compensationCents ++ instructionIf qual "Apply lesser discount in disposition year or at death while holding.",
   centsIf qual (z.armsLengthProceedsCents-costCents z),
   centsIf qual (discount z),
   centsIf qual w.adjustedBasisCents ++ instructionIf qual "Determine variable option price as if exercised at grant. Add ordinary compensation to basis.",
   instructionIf p.election83i "Exclude from statutory purchase plan options."]

def grantWithTerms (accumulated : Nat) : RestrictedOptionUse :=
  ⟨trancheFirst accumulated,[.payWithGrantingCompanyStock],true,none⟩

def customerOptions (early : Bool) := (willow early).lot

theorem purchase_before_anniversary_changes_pay :
    coveredShares (customerOptions true) ∧ coveredShares (customerOptions false) ∧
    (splitting (customerOptions true)).compensationCents = 30000 ∧
    (splitting (customerOptions false)).compensationCents = 20000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
