import Incorporated
import TaxCode.Forms.ScheduleD
import TaxLaw.AffordableHousing
import TaxLaw.CaliforniaLossOrigins
import TaxLaw.ChargesForGoods
import TaxLaw.CheckCaliforniaHearingLimits
import TaxLaw.CheckCaliforniaOrdinanceDates
import TaxLaw.CheckCorporateTaxYearFuels
import TaxLaw.CheckCorporateTaxYearInvestment
import TaxLaw.CheckFederalCaliforniaLoss
import TaxLaw.CheckFederalCarDeductions
import TaxLaw.CheckFederalChildCredit
import TaxLaw.CheckFederalLevies
import TaxLaw.CheckFederalRetrofit
import TaxLaw.CheckPreparerCharges
import TaxLaw.CheckTrustAllocation
import TaxLaw.CheckWorksheetSchedule1A
import TaxLaw.CompromiseLiabilities
import TaxLaw.CountyServiceOffsets
import TaxLaw.DisabilityComparisons
import TaxLaw.FamilyAndReleaseTests
import TaxLaw.GasAwardRound
import TaxLaw.HomeAssistanceFacts
import TaxLaw.InformationReportingCharges
import TaxLaw.InvestmentDisposition
import TaxLaw.PayingApplicableCredits
import TaxLaw.PostponedForms
import TaxLaw.PrevailingProjectWage
import TaxLaw.QualifiedRefuelingStation
import TaxLaw.ReviewCorporateChildElection
import TaxLaw.ReviewFederalRemedies
import TaxLaw.ReviewFederalWorkers
import TaxLaw.ReviewIncomeCalifornia
import TaxLaw.ReviewIncomeContributions
import TaxLaw.ReviewIncomeValuation
import TaxLaw.ReviewMitigationSale
import TaxLaw.SellerDefense
import TaxLaw.StatePreparerSanctions
import TaxLaw.StudentCreditReturns
import TaxLaw.TimeGrantedToFile
import TaxLaw.VehicleUse

/-! Conflicting statutory, regulatory and filing instructions. The proofs
compare outcomes for the same facts. Sources and applicable periods are
recorded in LAW_CONFLICTS.md. -/

namespace TaxLaw.LawConflictExamples
open CaliforniaEvidence ContributionEvidence

/-- Schedule CA 540NR line 19a, at the positive 40% pre-alimony AGI ratio
    in the registered 2025 case. Dollars rounded after multiplication. -/
theorem forty_percent_support (paid : Nat) :
    Sourced.ratable paid 40000 100000 = some ((2 * paid + 2) / 5) := by
  simp [Sourced.ratable, California.nearest, show max (40000 : Int) 0 = 40000 from rfl]
  omega

theorem support_by_period (resident away : Nat) :
    supportAmounts {move with
        qualifyingResidentDollars := resident
        qualifyingNonresidentDollars := away} =
      some (resident + (2 * away + 2) / 5, (2 * (resident + away) + 2) / 5) := by
  simp [supportAmounts, move, forty_percent_support]

/-- For a $1 resident payment the two readings can coincide by rounding.
    For larger resident payments they differ for every nonresident amount. -/
theorem support_gap (resident away form annual : Nat)
    (h : supportAmounts {move with
        qualifyingResidentDollars := resident
        qualifyingNonresidentDollars := away} = some (form,annual)) :
    annual ≤ form ∧ 3 * resident / 5 ≤ form - annual ∧
      form - annual ≤ (3 * resident + 4) / 5 ∧
      (form = annual ↔ resident = 0 ∨ (resident = 1 ∧ (2 * away + 2) % 5 ≥ 3)) := by
  rw [support_by_period] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  omega

/-- Compare thresholds on one measured amount. The legal tests can use
    different measures (forecast versus receipts), so preserve both. -/
theorem coast_receipts_window (amount : Nat) :
    amountMatters amount 250000 200000 ↔ 200000 ≤ amount ∧ amount < 250000 := by
  simp only [amountMatters]
  by_cases l : amount < 200000 <;> by_cases h : amount < 250000 <;>
    simp [l,h] <;> omega

theorem coast_estimate_and_actual :
    let rows := (minimum .coast (trial .coast)).map CodeConstructionLaw.judge
    rows[7]? = some (.enacted (.finding "Article estimate test fails" false)) ∧
    rows[9]? = some (.enacted (.finding "Actual receipts reach the §18873(c)(2) minimum" false)) :=
  by decide +kernel

theorem growth_year_transition (principal earnings : Nat) :
    let item := Withdrawal.growthExcess principal earnings
    ((retirement ⟨2025,item⟩).map CodeConstructionLaw.judge)[4]? = some .unmet ∧
    ((retirement ⟨2026,item⟩).map CodeConstructionLaw.judge)[4]? =
      some (.enacted (.units "California §17509.5(c) additional tax on excess return in cents" 0)) :=
  ⟨rfl,rfl⟩

open CheckTrustAllocation

/-- One nonresident trustee, two noncontingent interests in the ratio 1:3.
    Any California-source income is included before apportionment. -/
theorem trust_by_head_or_interest (here q : Nat) :
    let f := {differentRights with californiaSource := here, otherSources := 4 * q}
    TrustIncome.taxedHere (situs f false) = here + 2 * q ∧
      TrustIncome.taxedHere (situs f true) = here + q := by
  simp [differentRights, situs, vested, TrustIncome.taxedHere, TrustIncome.first,
    TrustIncome.second, DRD.ratio,
    show List.filter FiduciaryLaw.location [.corporate false] = [] from rfl]
  omega

#print axioms forty_percent_support
#print axioms support_by_period
#print axioms support_gap
#print axioms coast_receipts_window
#print axioms coast_estimate_and_actual
#print axioms growth_year_transition
#print axioms trust_by_head_or_interest
end TaxLaw.LawConflictExamples

namespace TaxLaw.LawConflictExamples
open Disposition

/-- RTC §§18041.5(b), 24955(b). The ambiguity affects this sale path only
    over the half-open interval between the two commitment lengths. -/
theorem condominium_commitment (company : Bool) (p : Project)
    (route : p.route = .assistedCondominiums) :
    sellerPath company p = none ↔
      p.condominiumConversion783 ∧ majority p ∧ assistedBuyer p ∧
      min 30 p.remainingAssistanceYears ≤ p.yearsOfAffordability ∧
      p.yearsOfAffordability < max 30 p.remainingAssistanceYears := by
  simp [sellerPath, route, mandatoryYears]
  grind

/-- IRC §4483(d)(1) and 26 CFR §41.4483-3(a). Actual use governs
    termination and refund separately from this first suspension. -/
theorem suspension_only_at_limit (x : SpecialExcise.RoadUse) :
    (SpecialExcise.truckAccount x).agreedSuspension = none ↔
      SpecialExcise.annualCents x > 0 ∧ x.furnishedRequiredForecast ∧
        x.reasonableMilesExpected = (if x.qualifyingAg then 7500 else 5000) := by
  simp [SpecialExcise.truckAccount, SpecialExcise.hold, SpecialExcise.cap]
  grind

#print axioms condominium_commitment
#print axioms suspension_only_at_limit
end TaxLaw.LawConflictExamples

namespace TaxLaw.LawConflictExamples
open Incorporation

/-- A general California incorporation has four possible outcomes other than
    yielding to a special rule. Only a targeted denial can exclude a provision. -/
theorem general_cannot_exclude (p : Adoption) (x : Context) :
    evaluate (.adopt p) x ≠ .excludedHere := by
  cases x.higher p.source <;>
    simp [evaluate, ordinary, Directive.source, specified] <;> grind

/-- Necessary as well as sufficient for the special rule to exclude exactly
    this federal provision here. Unresolved priority cannot produce a denial. -/
theorem exclusion_of_adopted_provision (p : Overlap) (x : Context) :
    paired p x = .excludedHere ↔
      x.address = p.address ∧ x.regime = p.regime ∧ x.operative p.denial.source ∧
      (p.denial.rule.condition.isEmpty || x.holds p.denial.source p.denial.rule.condition) ∧
      (p.denial.rule.unlessText.isEmpty || !x.holds p.denial.source p.denial.rule.unlessText) ∧
      x.higher p.denial.source = some false := by
  have never := general_cannot_exclude p.base x
  by_cases hit : x.address = p.address
  · have falls : paired p x = .excludedHere ↔ evaluate (.deny p.regime p.denial) x = .excludedHere := by
      cases e : evaluate (.deny p.regime p.denial) x <;> simp [paired, hit, e, never]
    rw [falls]
    cases h : x.higher p.denial.source with
    | none => simp [evaluate, ordinary, Directive.source, h]; grind
    | some b =>
      cases b <;> simp [evaluate, ordinary, applies, exception, Directive.source,
        Directive.regime, hit, p.sameTarget, h] <;> grind
  · simp [paired, hit]

set_option maxRecDepth 50000 in
theorem recorded_exclusions :
    (Incorporated.overlaps.filter (·.regime == .individual)).length = 91 ∧
    (Incorporated.overlaps.filter (·.regime == .corporation)).length = 22 ∧
    Incorporated.overlaps.all (fun p =>
      p.denial.rule.condition.isEmpty && p.denial.rule.unlessText.isEmpty) := by
  decide +kernel

/-- The cited exclusion sentence has no local condition in these 113 pairs.
    Other paragraphs can still limit its legal force or priority. -/
theorem listed_exclusion (p : Overlap) (x : Context) (listed : p ∈ Incorporated.overlaps) :
    paired p x = .excludedHere ↔ x.address = p.address ∧ x.regime = p.regime ∧
      x.operative p.denial.source ∧ x.higher p.denial.source = some false := by
  have h := (List.all_eq_true.mp recorded_exclusions.2.2) p listed
  simp only [Bool.and_eq_true] at h
  simp [exclusion_of_adopted_provision, h.1, h.2]

#print axioms recorded_exclusions
#print axioms listed_exclusion
#print axioms general_cannot_exclude
#print axioms exclusion_of_adopted_provision
end TaxLaw.LawConflictExamples

namespace TaxLaw.LawConflictExamples
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

-- §152 and Form 1040. Dependency is returned as (child, relative).
open IncomeDeductionsLaw in
theorem dependent_refund_only :
    dependent152 (studentAndRefund .literal) = some (false,false) ∧
    dependent152 (studentAndRefund .pub501) = some (true,false) :=
  both_joint_return_readings

-- §1(h). The rate bases are in dollars, the resulting tax in cents.
open TaxCode.Forms.ScheduleD in
theorem dividends_exceeding_taxable_income :
    let dividends : Inputs := ⟨.single,54250,70000,0,0,0⟩
    literalB dividends = 54250 ∧ w22 dividends = 48350 ∧ w47 dividends = 88500 := by
  decide +kernel

-- §911. AGI and gross/net amounts are in cents. Car, tips and overtime
-- deductions are in cents, SALT in twentieths of a cent, credits for
-- children and the senior deduction in hundredths of a cent, and LLC
-- in dollars.
open CheckFederalCarDeductions CheckFederalEnergyCosts in
theorem car_deduction :
    let i : CheckFederalSenior.Income := ⟨6000000,0,0,0,0⟩
    let amount := fun (n : Int) => cash (allowable 100000 (steps false n))
    amount (CheckFederalSenior.scheduleMagi i 4000000 0) = ⟨100000,1⟩ ∧
      amount (CheckFederalSenior.modified (i.from2555 4000000 100000)) = ⟨80000,1⟩ := by
    decide +kernel

open CheckFederalLevies CheckFederalSenior in
theorem foreign_salt_limit :
    let i : Income := ⟨50000000,0,0,0,0⟩
    cap false (scheduleMagi i 4000000 0) = 2800000*20 ∧
    cap false (modified (i.from2555 4000000 1000000)) = 2500000*20 := by decide +kernel

open CheckWorksheetSchedule1A in
theorem foreign_tips_and_overtime :
    form (family 26000000) 4000000 0 = (0,2500000,1500000) ∧
    actual (family 26000000) = some (0,2490000,1490000) :=
  ⟨household.2.2.2.2, household.2.2.2.1⟩

open CheckFederalChildWorksheet CheckFederalChildCredit in
theorem foreign_child_ceiling :
    let c := calculate foreignWorker false .ordinary ⟨1,0⟩
    c.statute = ⟨22000000,0⟩ ∧ c.printed = ⟨21500000,0⟩ :=
  housing_deduction_differs_from_exclusion.2.2

open CheckFederalSenior TaxCode.Individual in
theorem foreign_tuition_phaseout :
    let i : Income := ⟨4000000,0,0,0,0⟩
    let llc := fun (m : Int) => (D.education2025 .single (m/100) [] 10000 false).llc
    llc (scheduleMagi i 4000000 0) = 2000 ∧
    llc (modified (i.from2555 4000000 1000000)) = 0 := by decide +kernel

-- §22. Both calculations use the federal filing result in dollars.
open Subclauses in
theorem disability_on_joint_itemized_return :
    let family : DisabilityHome :=
      ⟨⟨58,some (diagnosed true),8000,0⟩,some ⟨58,some (diagnosed true),0,0⟩,4000,0⟩
    let wages := disabilityBase family
    let household := {wages.base.household with charitableCash := 1500}
    let observed := fun (itemize : Bool) =>
      let base := {wages.base with household, federalItemize := some itemize}
      (Personal.calculate {wages with base}).toOption.map fun p =>
        let r := consideredR (scheduleFrom family p)
        (p.federal.line.agi, p.federal.line.taxableIncome, p.federal.line.taxBeforeCredits,
          r.literal.allowed, r.filingInstructions.allowed)
    observed true = some (12000,10500,1053,975,600) ∧
    observed false = some (12000,0,0,0,0) := by decide +kernel

-- §24. Outcomes are in hundredths of a cent. The second comparison
-- assumes taxable earned income and eligibility to claim on Form 1040-SS.
open CheckFederalChildWorksheet CheckFederalChildCredit in
theorem other_dependent_refund :
    reportedDifference.statute.refundableHundredthCent = 2000000 ∧
    reportedDifference.printed.refundableHundredthCent = 7000000 := by decide +kernel

open CheckFederalChildWorksheet CheckFederalChildCredit in
theorem puerto_wages :
    let claim := {puerto with
      agiCents := 1000000
      excluded933Cents := 0
      taxable32EarnedCents := 1000000
      payroll := ⟨76500,0,0,0,0⟩}
    let c := calculate claim false .puertoRico ⟨1,0⟩
    c.statute.refundableHundredthCent = 11250000 ∧
      c.printed.refundableHundredthCent = 7650000 := by decide +kernel

-- §25A. Actual support and identification dates affect separate credits.
open BusinessCreditsLaw in
theorem student_at_exact_half :
    (learningAccount false (halfSupportStudy 10000)).map (·.aotcRefund) = some 0 ∧
    (learningAccount true (halfSupportStudy 10000)).map (·.aotcRefund) = some 1000 := by
  decide +kernel

open BusinessCreditsLaw in
theorem late_student_id :
    let x := tuitionPaidBack .tinAfterDue
    (learningAccount false x).map (fun a => (a.taxes.lifetimeLearning,a.taxIncreaseInRefundYear)) =
      some (1600,280) ∧
    (learningAccount true x).map (fun a => (a.taxes.lifetimeLearning,a.taxIncreaseInRefundYear)) =
      some (0,0) := by decide +kernel

-- §25C. Independent items, oil requirements and missing panel codes.
open CheckFederalRetrofitLimits CheckFederalEnergyCosts in
theorem two_independent_air_conditioners :
    let items := [⟨.centralAir,200000,0⟩,⟨.centralAir,200000,0⟩]
    cash (total false items) = ⟨120000,1⟩ ∧ cash (total true items) = ⟨60000,1⟩ :=
  distinct_items_same_type

open CheckFederalRetrofit CheckFederalEnergyCosts in
theorem oil_and_panel :
    let furnace := {equipment with work := [
      ⟨.furnaceOrBoiler .oil false ⟨true,14,3,3,100⟩,article 200000,none⟩]}
    let wiring := {equipment with work := [⟨.exteriorDoor true,article 50000,
      some ⟨article 200000,true,200,true,false⟩⟩]}
    let eligible := fun site b => cash (annualAmount b {build with personalSites := [site]})
    eligible furnace false = ⟨60000,1⟩ ∧ eligible furnace true = ⟨0,1⟩ ∧
    eligible wiring false = ⟨75000,1⟩ ∧ eligible wiring true = ⟨15000,1⟩ := by
  decide +kernel

-- §30C. Dollars before the §38 limit.
open HouseholdCreditsLaw in
theorem bike_charger_reference :
    infrastructureCredit (chargeBike false) = none ∧
    (infrastructureCredit (chargeBike true)).map (·.business38) = some 90000 :=
  motorbike_reference

-- §179D. Costs, per-foot rates and deductions are in cents.
open IncomeDeductionsLaw CheckCorporate.EnergyInvestmentDates in
theorem ordinary_building_deduction :
    let x := {upgradeSample false with prior := [⟨2022,false,500000⟩]}
    (cents179D x).maximum = 116 ∧ perFoot179D x = 88 ∧
    energyExpense x = 380000 ∧ formExpense x = 660000 ∧
    Building.result x = ⟨true,380000,660000,true⟩ := by decide +kernel

open IncomeDeductionsLaw CheckCorporate.EnergyInvestmentDates in
theorem enhanced_building_deduction :
    let x := {upgradeSample true with prior := [⟨2022,false,100000⟩]}
    (cents179D x).maximum = 581 ∧ perFoot179D x = 470 ∧
      Building.result x = ⟨true,4600000,4700000,true⟩ := by decide +kernel

open IncomeDeductionsLaw in
theorem preceding_four :
    let x := {upgradeSample true with prior := [⟨2025,true,100000⟩]}
    prior179D x = 100000 ∧ prior7205 x = 0 ∧
    energyExpense x = 4600000 ∧ formExpense x = 4700000 := by decide +kernel

open IncomeDeductionsLaw in
/-- Before the cost and allocation caps, assuming both methods counted
    the same prior building deductions. All amounts are in cents. -/
theorem building_limit_gap (x : EnergyProject) (same : prior7205 x = prior179D x) :
    let gross := perFoot179D x * x.squareFeet
    let maximum := (cents179D x).maximum * x.squareFeet
    let prior := prior179D x
    room179D x ≤ room7205 x ∧
      room7205 x - room179D x = min (min gross prior) (min (maximum-prior) (maximum-gross)) := by
  have h : perFoot179D x * x.squareFeet ≤ (cents179D x).maximum * x.squareFeet :=
    Nat.mul_le_mul_right x.squareFeet (Nat.min_le_left _ _)
  simp only [room179D,room7205,same]
  omega

-- §40A. Amounts are in cents for each producer lot.
open CheckCorporate.FuelTransitions.Farm in
theorem june_producer :
    result {sample with
      sale := ⟨2025,6,30⟩
      lot := 1000
      earlierIRSFormGallons := 0
      earlierLiteralWindowGallons := 0} = ⟨10000,0,true⟩ := by decide +kernel

open CheckCorporate.FuelTransitions.Farm in
theorem producer_remaining_gallons_july :
    result sample = ⟨20000,30000,true⟩ ∧
    result {sample with allInputsFromUSMexicoCanada := false} = ⟨0,0,false⟩ :=
  volume_conflict_survives_july

-- §§139L and 2031. Residual basis and gross estate exclusion in dollars.
open ValuationEvidence in
theorem adjusted_debt :
    let p : ProtectedLaw.Attributable265 := ⟨true,3200,800000,200000,false⟩
    editorialBasis p / 4 = 150000 ∧ unmodifiedBasis p / 4 = 0 := by decide +kernel

open ValuationEvidence Succession IncomeDeductionsLaw in
theorem estate_easement_both_amounts :
    let base := timber.valueInGrossEstate - timber.debtRetainedRightsAnd2055f
    base = 800000 ∧ maximumU [timber] = 304000 ∧
      min 500000 (DRD.ratio (printedUPercentage timber) 100 base) = 320000 := by decide +kernel

-- §§6434 and 6659. The proposed definition is conditional. These
-- elections concern a 2025 birth and a 2026 application.
open ReviewCorporate in
theorem eligibility_for_penalty :
    let sameDay := {duplicatePilot with
      previous := .noPrior
      ssnIssued := some duplicatePilot.filedOn
      conduct := some ⟨false,true,.none⟩}
    pilotDollars sameDay = some 0 ∧
    penaltyForChild false sameDay = some 0 ∧ penaltyForChild true sameDay = some 500 := by decide +kernel

open ReviewCorporate in
theorem child_prior_election_unprocessed :
    let claim := {duplicatePilot with previous := .madeButNotProcessed, conduct := none}
    childForPilot false claim = some false ∧ childForPilot true claim = some true ∧
    pilotDollars claim = some 1000 ∧
    pilotDollars {claim with previous := .processed} = some 0 := by decide +kernel

-- §§7429, 7436 and 6081. Review duties and notice/filing dates.
open ReviewFederal BusinessCreditsLaw CodeConstructionLaw in
theorem political_assessment_review_gap :
    let request := {heardPromptly with action := rescueExempt}
    let findings := (assessmentIssues request).map judge
    (hearing7429 request).any (fun t => t.permitted && t.timely) = true ∧
    findings.length = 6 ∧ findings[0]? = some .unmet ∧
    (findings[3]?.map fun r => match r with
      | .enacted (.conflict _) => true
      | _ => false) = some true ∧
    (findings.drop 4).all (fun r => match r with
      | .enacted (.duty _) => true
      | _ => false) = true := by decide +kernel

open ReviewFederal in
theorem foreign_petition_between_dates :
    let abroad := {workerExample with outsideUS := true, filed := some ⟨2025,11,3⟩}
    workerLimit workerExample = some ⟨2025,10,23⟩ ∧
    workerLimit abroad = some ⟨2025,12,22⟩ ∧
    (workerLimit abroad).bind (petitionWithinLimit abroad) = none := by decide +kernel

open CodeConstructionLaw in
theorem corporation_extension_under_regulation :
    let q := corporateTiming false
    (automaticText q).bind (extendedByMonths q) = some ⟨2026,9,15⟩ ∧
      (corporation7004 q).bind (extendedByMonths q) = some ⟨2026,10,15⟩ :=
  corporate_2025_end_dates.2

#print axioms dependent_refund_only
#print axioms dividends_exceeding_taxable_income
#print axioms car_deduction
#print axioms foreign_salt_limit
#print axioms foreign_tips_and_overtime
#print axioms foreign_child_ceiling
#print axioms foreign_tuition_phaseout
#print axioms disability_on_joint_itemized_return
#print axioms other_dependent_refund
#print axioms puerto_wages
#print axioms student_at_exact_half
#print axioms late_student_id
#print axioms two_independent_air_conditioners
#print axioms oil_and_panel
#print axioms bike_charger_reference
#print axioms ordinary_building_deduction
#print axioms enhanced_building_deduction
#print axioms preceding_four
#print axioms building_limit_gap
#print axioms june_producer
#print axioms producer_remaining_gallons_july
#print axioms adjusted_debt
#print axioms estate_easement_both_amounts
#print axioms eligibility_for_penalty
#print axioms child_prior_election_unprocessed
#print axioms political_assessment_review_gap
#print axioms foreign_petition_between_dates
#print axioms corporation_extension_under_regulation
end TaxLaw.LawConflictExamples

namespace TaxLaw.LawConflictExamples

/-- Regulation 1703(c)(3)(D)1 as printed, in cents. The 2025 amendment
    to §6597 instead uses $1,500 and 25%, based on the determination date. -/
def formerSmall6597 (q : Merchants.Retained) :=
  q.notTimelyRemittedCents ≤ 100000 * q.periodMonths ||
    20 * q.notTimelyRemittedCents ≤ q.collectedTaxLiabilityCents

theorem retained_sales_small_preserved (q : Merchants.Retained) (h : formerSmall6597 q) :
    Merchants.small q ∧ Procedure.branch Merchants.keepRule q = 0 := by
  have e : Merchants.small q := by
    simp only [formerSmall6597, Merchants.small, Bool.or_eq_true, decide_eq_true_eq] at *
    omega
  exact ⟨e, by simp [Procedure.branch, Merchants.keepRule, e]⟩

theorem retained_sales_new_exemptions (q : Merchants.Retained) :
    Merchants.small q ∧ ¬formerSmall6597 q ↔
    max (100000 * q.periodMonths) (q.collectedTaxLiabilityCents / 20) <
      q.notTimelyRemittedCents ∧
    q.notTimelyRemittedCents ≤
      max (150000 * q.periodMonths) (q.collectedTaxLiabilityCents / 4) := by
  simp only [formerSmall6597, Merchants.small, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- Single month, knowingly collected, no independent excuse.
    The assessment is made on February 1, 2025. -/
def salesMonth6597 (unpaid : Nat) : Merchants.Retained :=
  { Merchants.kept unpaid false with periodMonths := 1, collectedTaxLiabilityCents := 1000000 }

theorem retained_sales_2025_amounts :
    let q := salesMonth6597 200000
    (Merchants.fine q).toOption = some ⟨true, true, false, 0⟩ ∧
    (if formerSmall6597 q then 0 else Merchants.keepRule.ordinary q) = 80000 ∧
    (Merchants.fine (salesMonth6597 250000)).toOption = some ⟨true, true, false, 0⟩ ∧
    (Merchants.fine (salesMonth6597 250001)).toOption = some ⟨true, false, false, 100000⟩ :=
  by decide +kernel

/-- Free fill delivered by the seller before title passes. The $300
    charge is separately stated and the reasonable charge is $200. -/
def freeFillInvoice : GoodsLaw.Invoice :=
  ⟨{ money := 0 }, none, false, [], ⟨30000,true,true,20000,true⟩,
    0, false, ⟨0,false,false,false,false,false⟩, none, 0, true⟩

/-- Under the upper bound in Regulation 1628(c)(1), at least $100
    remains in the measure. This leaves the precise exclusion open. -/
theorem free_fill_price_and_receipts (allowed : Nat)
    (limit : allowed ≤ freeFillInvoice.landfill.reasonable) :
    GoodsLaw.documented false freeFillInvoice ∧ GoodsLaw.documented true freeFillInvoice ∧
    (Shops.accounts (GoodsLaw.figures false freeFillInvoice)).salesPriceCents = 0 ∧
    (Shops.accounts (GoodsLaw.figures true freeFillInvoice)).receiptsCents = 0 ∧
    freeFillInvoice.landfill.amount - allowed ≥ 10000 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  change allowed ≤ 20000 at limit
  change 30000 - allowed ≥ 10000
  omega

open MitigationSale in
theorem replacement_land_basis_candidates :
    eligible stateSale timely ∧
    (gain false timely).recognized = 20000 ∧ (gain true timely).recognized = 20000 ∧
    timely.cost1012 - (gain false timely).deferred = 200000 ∧
    timely.cost1012 - (gain true timely).deferred = 200000 ∧
    timely.cost1012 = 280000 := by decide +kernel

#print axioms retained_sales_small_preserved
#print axioms retained_sales_new_exemptions
#print axioms retained_sales_2025_amounts
#print axioms free_fill_price_and_receipts
#print axioms replacement_land_basis_candidates

end TaxLaw.LawConflictExamples

namespace TaxLaw.LawConflictExamples

open CheckFederalCaliforniaLoss CorporateEarningsLaw

theorem state_loss_2025_limits (q : CarryLaw.WindowCA) (year : q.year = 2025)
    (balance : q.unused ≤ q.entireLoss) :
    cap q = .ordinary (20, 0) := by
  simp [cap, remaining, CarryLaw.stateLimits, Loss.caPeriod, Loss.californiaBack,
    Loss.caBackPercent, year, balance]

theorem carryback_after_first_claim (co : Bool) (x : AnnualStateLoss) :
    (lossCalendar co x).2 =
      Loss.californiaBack x.selected.business.year x.target x.yearLoss x.carrybackWaived -
        x.alreadyAbsorbed := by
  simp [lossCalendar, CarryLaw.stateLimits]

/-- $10,000 ordinary loss for 2013, $4,000 already applied to 2011.
    The unused carryback pool is $1,000. The final call shows what happens
    if the unabsorbed balance of the entire loss is passed instead. -/
theorem carryback_pool_for_2012 :
    (lossCalendar true { secondBackYear 4000 with yearLoss := 10000 }).2 = 1000 ∧
    cap ⟨2013, 0, false, 2012, 10000, 1000, false⟩ = .ordinary (20,1000) ∧
    cap ⟨2013, 0, false, 2012, 10000, 6000, false⟩ = .ordinary (20,5000) :=
  by decide +kernel

#print axioms state_loss_2025_limits
#print axioms carryback_after_first_claim
#print axioms carryback_pool_for_2012
end TaxLaw.LawConflictExamples

namespace TaxLaw.LawConflictExamples

open StateProcedureLaw
open California (Date)

/-- One original Form 593 owed to the state under §18662(g)(1).
    The first complete filing cures the omission. The same facts establish
    any reasonable-cause waiver in both models. -/
def single593 (q : CheckPreparerCharges.Closing) : InformationCharges :=
  let item := { missingWithholdingDocument false q.required.year with
    deadline := q.required, correctBy := some q.filed,
    reasonableCauseNoNeglect := q.reasonableCauseAndNoWillfulNeglect }
  { reportingTransition q.required.year with
    returns := [item], statements := [], statementsDue := 0,
    otherReporting6723 := ⟨0,0⟩, rolloverExplanations402f := ⟨0,0⟩ }

/-- Same due year. Compare the August 1 and six-month cutoffs.
    informationCharge returns cents. The Form 593 comparison returns dollars. -/
theorem withholding_august_cutoff :
    let q : CheckPreparerCharges.Closing := ⟨⟨2025,8,20⟩,⟨2025,10,10⟩,false⟩
    informationCharge false (single593 q) = some 13000 ∧
    CheckPreparerCharges.compare q = .ordinary ⟨80,80,false⟩ ∧
    informationCharge false (single593 {q with filed := ⟨2025,9,19⟩}) = some 4000 ∧
    CheckPreparerCharges.compare {q with filed := ⟨2025,9,19⟩} = .ordinary ⟨40,40,false⟩ :=
  by decide +kernel

/-- The same delay can fall in different schedules under §19183(h) and FTB 1016. -/
theorem withholding_due_year :
    let q : CheckPreparerCharges.Closing := ⟨⟨2025,12,22⟩,⟨2026,1,7⟩,false⟩
    informationCharge false (single593 q) = some 4000 ∧
    CheckPreparerCharges.compare q = .special ⟨40,60,true⟩ ∧
    informationCharge false (single593 {q with reasonableCauseAndNoWillfulNeglect := true}) = some 0 ∧
    CheckPreparerCharges.compare {q with reasonableCauseAndNoWillfulNeglect := true} = .ordinary ⟨0,0,false⟩ :=
  by decide +kernel

/-- §19166. Whole-dollar fees, ordinary non-shelter position, no prior payment. -/
theorem ordinary_fee_disagreement (fee : Nat) :
    let p := Preparers.prepared fee false
    (Preparers.atRates true false p).initialOrdinaryCents ≠
      (Preparers.atRates true true p).initialOrdinaryCents ↔ fee ≥ 334 := by
  simp [Preparers.prepared,Preparers.atRates,Preparers.ordinary,Preparers.support]
  omega

theorem reckless_fee_disagreement (fee : Nat) :
    let p := {Preparers.prepared fee false with willfulOrRecklessCaused := true}
    (Preparers.atRates true false p).additionalRecklessCentsAfterPaidOrdinary ≠
      (Preparers.atRates true true p).additionalRecklessCentsAfterPaidOrdinary ↔ fee ≥ 6667 := by
  simp [Preparers.prepared,Preparers.atRates]
  omega

/-- Follow each assessment into the same 15% payment-and-refund-claim procedure. -/
theorem preparer_collection_stay :
    let x := challengedPreparer
    let base := (statePreparerAssessment false x).initialOrdinaryCents
    let chart := (statePreparerAssessment true x).initialOrdinaryCents
    penaltyStay {x.dispute with assessedCents := base} = true ∧
    penaltyStay {x.dispute with assessedCents := chart} = false ∧
    penaltyStay {x.dispute with assessedCents := chart, tenderCents := 5624} = false ∧
    penaltyStay {x.dispute with assessedCents := chart, tenderCents := 5625} = true :=
  by decide +kernel

/-- §§20622, 20630.5, 20639.8, 20640.8. Fiscal year 2025–26. -/
theorem postponement_filing_edges :
    let atDate := fun d : Date => Postponement.file ⟨2025,d,[],none⟩
    atDate ⟨2025,9,30⟩ = .outside ∧
    atDate ⟨2025,10,1⟩ = .instructionsDiffer ∧
    atDate ⟨2025,10,2⟩ = .onTime ∧
    atDate ⟨2026,2,10⟩ = .onTime ∧
    atDate ⟨2026,2,11⟩ = .outside := by decide +kernel

/-- §20505(b) versus the disability-at-application test on SCO's 2025–26 form.
    Restrict the comparison to applicants without blindness. The two combined
    flags then record qualifying disability on their respective dates. -/
theorem postponement_february_disability (p : Postponement.Program) (x : Postponement.Person)
    (ht : Postponement.deferred p = true) :
    (Postponement.personal p x = true ∧
      (decide (62 ≤ x.ageDec31) || x.blindOrDisabledAtApplication) = false) ↔
    (x.ageDec31 < 62 ∧ x.blindOrDisabledAtApplication = false ∧ x.blindOrDisabledFeb10 = true) := by
  simp [Postponement.personal,ht]
  grind

open CheckCalifornia.Amendment in
/-- §7265. Whether these dates are the legally operative local records is external. -/
theorem district_cross_year_vote :
    let b : TaxBallot := ⟨⟨2025,8,15⟩,⟨2025,11,4⟩,⟨2026,1,1⟩⟩
    opensInTime b.adopted b.operative = true ∧
    opensInTime b.election b.operative = false ∧
    quarterRun b = .needs dateCheck ∧
    quarterRun {b with operative := ⟨2026,4,1⟩} = .ordinary true := by decide +kernel

open CheckCalifornia in
/-- §41169 and OTA §30702. Compare per-issue caps before any award. -/
theorem fees_after_claim_before_denial :
    let e : HearingExpense := ⟨"billing",.refund 10 (some 60),35,18000,15000,true,3600,
      false,false,.individualRepresentative⟩
    issueCost .emergencyPhone false ["billing"] e = 15000 ∧
    issueCost .emergencyPhone true ["billing"] e = 0 ∧
    issueCost .emergencyPhone true ["billing"] {e with incurredDay := 61} = 15000 :=
  by decide +kernel

#print axioms withholding_august_cutoff
#print axioms withholding_due_year
#print axioms ordinary_fee_disagreement
#print axioms reckless_fee_disagreement
#print axioms preparer_collection_stay
#print axioms postponement_filing_edges
#print axioms postponement_february_disability
#print axioms district_cross_year_vote
#print axioms fees_after_claim_before_denial

end TaxLaw.LawConflictExamples

namespace TaxLaw.LawConflictExamples
open StateProcedureLaw

/-- Alternative grammatical reading of the business clause in §40211.5(c)
    and its parallels. Limit "no longer" to the transferred business. -/
def disjunctiveBusinessTest (p : OfferOrigin) : Bool :=
  p.discontinuedOrTransferred &&
    (!p.controlsOrAssociatedWithTransfer || p.controlsOrAssociatedWithSimilarBusiness)

/-- Compare only the ordinary closed-business test. Neither result by itself
    resolves the agency's discretion, means test or separate grounds. -/
theorem closed_business_disagreement (p : OfferOrigin) :
    disjunctiveBusinessTest p ≠ formerOwner p ↔
    p.discontinuedOrTransferred = true ∧ p.controlsOrAssociatedWithSimilarBusiness = true := by
  unfold disjunctiveBusinessTest formerOwner
  cases p.discontinuedOrTransferred <;> cases p.controlsOrAssociatedWithTransfer <;>
    cases p.controlsOrAssociatedWithSimilarBusiness <;> decide

/-- The energy surcharge has no parallel temporary provision.
    §7093.6(c)(2)(A) instead covers qualifying unreimbursed sales tax. -/
theorem closed_account_and_sales_exception :
    let c := {formerOwnerExample with controlsOrAssociatedWithSimilarBusiness := true}
    let p := {c with
      seeksQualifiedCompromise := true, articleStartsAt := 6481,
      noReimbursementEvidenceFoundByAgency := true}
    disjunctiveBusinessTest c = true ∧
    basisForOffer (.excise (.program .energy)) .standing c = false ∧
    basisForOffer .sales .until2028 c = false ∧
    basisForOffer .sales .until2028 p = true ∧
    basisForOffer .sales .until2028 {p with noReimbursementEvidenceFoundByAgency := false} = false ∧
    basisForOffer .sales .from2028 p = false := by decide +kernel

/-- The two versions of each of the nine temporary statutes switch on this
    date. The model selects the edition at compromise. -/
theorem last_day_temporary_compromise (k : CompromiseProgram)
    (h : (qualifyingArticles k).isEmpty = false) :
    inOfferEdition k .until2028 ⟨2027,12,31⟩ = true ∧
    inOfferEdition k .until2028 ⟨2028,1,1⟩ = false ∧
    inOfferEdition k .from2028 ⟨2028,1,1⟩ = true := by
  simp only [inOfferEdition, h]
  decide +kernel

#print axioms closed_business_disagreement
#print axioms closed_account_and_sales_exception
#print axioms last_day_temporary_compromise
end TaxLaw.LawConflictExamples

namespace TaxLaw.LawConflictExamples
open BusinessCreditsLaw
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

/-- §6417(d)(2)(A). Assume the §48 credit and restricted grant amounts in
    localGrant. Do not apply the stand-alone §50(b)(4)(A)(i) disallowance. -/
theorem subdivision_elective_payment :
    usePercent .energy {ordinaryAssetUse with user := .government} = some 0 ∧
    grossShifting {localGrant with owner := .stateOrSubdivision} = some 20000 := by
  decide +kernel

/-- Treasury's §1.6417-6(b) example. The credit was entirely paid in 2023. -/
theorem government_recapture_second_year :
    Incentives.basisPart (energyHalf .energy) 100000 = 50000 ∧
    investmentRecapture {earlyDisposition 2 with
      placed := ⟨2023,12,1⟩, changed := ⟨2025,7,1⟩, prior := [⟨2023,100000,0⟩],
      affectedCarry := [], affectedPassive := 0} = some ⟨80,80000,0,[],0,40000⟩ := by
  decide +kernel

/-- Hypothetical Phase III claim. Evidence, certification, and service dates
    come from testAward. No earlier progress claims. Dollars. -/
def coalLot (basisExcluded : Nat) (awardSurvives := true) : CoalProject :=
  {coalTest 7000 with
    award := {testAward with
      submitted := ⟨2021,3,1⟩, accepted := ⟨2021,5,27⟩,
      timelySurvivingAgencyAward := awardSurvives,
      grossAssetBasis := 100000, disallowedFinancingBasis := basisExcluded,
      basisTakenAsProgress := 0, priorCertifiedInvestment := 0,
      designatedInvestment := 100000}}

/-- Form 3468 Part II versus a *conditional* reading of §48(a)(4).
    For the latter, assume the proceeds ratio represents the entire project. -/
def twoCoalAmounts (start : California.Date) (excluded : Nat)
    (financing : TaxExemptFunding) (survives := true) : Nat × Nat :=
  let form := coalDetermined (coalLot excluded survives)
  let byReference := if start.stamp ≤ 20220816 then form
    else fundedCredit financing (coalDetermined (coalLot 0 survives))
  (form, byReference)

theorem coal_bonds_start_boundary :
    twoCoalAmounts ⟨2022,8,16⟩ 20000 ⟨20000,100000⟩ = (24000,24000) ∧
    twoCoalAmounts ⟨2022,8,17⟩ 20000 ⟨20000,100000⟩ = (24000,25500) := by
  decide +kernel

theorem coal_subsidy_bank_and_revoked_award :
    twoCoalAmounts ⟨2022,8,17⟩ 20000 ⟨0,100000⟩ = (24000,30000) ∧
    twoCoalAmounts ⟨2022,8,17⟩ 0 ⟨0,100000⟩ = (30000,30000) ∧
    twoCoalAmounts ⟨2022,8,17⟩ 20000 ⟨20000,100000⟩ false = (0,0) := by
  decide +kernel

theorem gas_prior_credit_and_late_service :
    unusedGas (priorGas false) = 24000 ∧
    unusedGas (priorGas true) = 0 ∧
    earnedGasProject {priorGas false with project :=
      {(priorGas false).project with placed := ⟨2025,1,1⟩, assetService := ⟨2025,1,1⟩}} = 0 := by
  decide +kernel

theorem prevailing_wage_correction_and_penalty :
    let w : WorkerCorrection := ⟨1000,50,false,false,1050,5000,none⟩
    let intentional := {w with intentionalDisregard := true}
    (workerDue w, workerPenalty w, wageMet w) = (1050,5000,true) ∧
    (workerDue intentional, workerPenalty intentional, wageMet intentional) = (3150,10000,false) := by
  decide +kernel

/-- T.D. 9998. One underpaid worker and 50 hours short of the apprentice
    requirement. Both failures are intentional. All corrections were timely. -/
def agreementExample (covered : Bool) : RenewableClaim :=
  let w : WorkerCorrection := ⟨1000,50,true,covered,3150,0,none⟩
  let a := {(recordedWork 180).training with
    qualifiedHoursAfterRatios := 100, unexcusedFailedHours := 50,
    intentionalDisregard := true, penaltyReliefApplies := covered}
  let p : LaborCompliance := ⟨⟨2024,7,1⟩,[w],[],a,true⟩
  let project := {renewableBill.project with
    labor := p, service := ⟨2025,1,1⟩, funding := ⟨250000,1000000⟩}
  -- One homogeneous block of eligible 2025 sales through early November.
  {renewableBill with project := project, soldKwh := 1000000, hydrogenKwh := 0}

theorem project_labor_agreement_relief :
    let yes := agreementExample true
    let no := agreementExample false
    let row := fun (claim : RenewableClaim) (i : Nat) =>
      (renewableLaborRows claim)[i]?.map (List.map CodeConstructionLaw.judge)
    fullPwa yes.project.labor = true ∧ fullPwa no.project.labor = false ∧
    wageMet ⟨1000,50,true,true,3149,0,none⟩ = false ∧
    row yes 20 = some [.enacted (.dollars 3150)] ∧
    row yes 21 = some [.enacted (.dollars 0)] ∧ row yes 33 = some [.unmet] ∧
    row no 21 = some [.enacted (.dollars 10000)] ∧
    row no 33 = some [.enacted (.dollars 25000)] ∧
    legacyOutput yes = 30600 ∧ legacyOutput no = 6120 := by
  decide +kernel

#print axioms subdivision_elective_payment
#print axioms government_recapture_second_year
#print axioms coal_bonds_start_boundary
#print axioms coal_subsidy_bank_and_revoked_award
#print axioms gas_prior_credit_and_late_service
#print axioms prevailing_wage_correction_and_penalty
#print axioms project_labor_agreement_relief
end TaxLaw.LawConflictExamples

namespace TaxLaw.LawConflictExamples

open CorporateEarningsLaw IncomeDeductionsLaw

/-- A $600,000 fire shortfall out of $3 million. Assume full proration to
    $2 million. Compare the maximum in former §97.036(g) as enacted in
    1993 with the half-shortfall ceiling in the 1994 and 2004 texts. -/
theorem county_fire_half_ceiling :
    let q := {highFireSpending 1993 3000000 with
      county := "Example County", generalFire1993 := 1110380}
    let unit := 1000000000000
    let priorMaximum := fireGapScaled q * 2000000 / (unit * q.allCountyShortfallsDollars * 2)
    let current := cappedFireGrant q
    supportsFireClaim q = true ∧ fireGapScaled q = 600000 * unit ∧
    priorMaximum = 200000 ∧ current.2 > 0 ∧ current.1 = 300000 * current.2 ∧
    namedFireReduction "Madera" = 100000 ∧ namedFireReduction "Tulare" = 200000 :=
  by decide +kernel

/-- RTC §20507(b) with former HSC §1312(c) read as current §1270(a).
    The first fact covers operation or licensure by one of the listed
    authorities. The other two cover a well-recognized church or denomination
    and its facility for the sick who rely on prayer or spiritual healing
    in the practice of that religion. -/
def medicalAbsence20507 (p : HomePeople)
    (publicOperationOrLicense runByAndForAdherents careBySpiritualMeans : Bool) : Bool :=
  let covered := publicOperationOrLicense || (runByAndForAdherents && careBySpiritualMeans)
  (withAbsence {p with institutionLicensedOrExempt := covered}).protectedMedicalAbsenceAtTest

/-- Exactly when dropping the old reference would remove protection
    against losing eligibility *because of this medical absence*. -/
theorem medical_institution_reference (p : HomePeople)
    (publicOperationOrLicense runByAndForAdherents careBySpiritualMeans : Bool) :
    medicalAbsence20507 p publicOperationOrLicense runByAndForAdherents careBySpiritualMeans ≠
      medicalAbsence20507 p publicOperationOrLicense false false ↔
    p.temporaryMedical = true ∧ p.principalImmediatelyBefore = true ∧ p.hospital = false ∧
    publicOperationOrLicense = false ∧ runByAndForAdherents = true ∧ careBySpiritualMeans = true := by
  unfold medicalAbsence20507 withAbsence Postponement.hospital
  dsimp
  cases p.temporaryMedical <;> cases p.principalImmediatelyBefore <;> cases p.hospital <;>
    cases publicOperationOrLicense <;> cases runByAndForAdherents <;> cases careBySpiritualMeans <;>
    decide

#print axioms county_fire_half_ceiling
#print axioms medical_institution_reference
end TaxLaw.LawConflictExamples
