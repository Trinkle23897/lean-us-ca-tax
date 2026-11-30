import TaxLaw.BusinessCreditEffects
import TaxLaw.BenefitsCredits

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

inductive EmploymentForShop where
  | commonLaw
  | leasedAfterInitialYear
  | formerIncludedInUniformityTest
  | excluded
  deriving Repr, DecidableEq, ToJson, FromJson

structure ShopWorker where
  category : EmploymentForShop
  selfEmployed401c : Bool
  sCorporation : Bool
  attributedStockOrVoteBps : Nat
  otherFivePercentOwner : Bool
  excludedOwnerRelationOrDependent : Bool
  seasonalUnderLaborRules : Bool
  days : Nat
  serviceHours : Nat
  wages3121Uncapped : Nat
  employerPremiumExcludingSalaryReduction : Nat
  atHhsAreaAverage : Nat
  deriving Repr, ToJson, FromJson

def shopShareholder (w : ShopWorker) := w.sCorporation && w.attributedStockOrVoteBps > 200
def shopOwner (w : ShopWorker) := w.otherFivePercentOwner || w.attributedStockOrVoteBps > 500
def premiumWorker (w : ShopWorker) := w.category != .excluded &&
  !(w.selfEmployed401c || shopShareholder w || shopOwner w || w.excludedOwnerRelationOrDependent)
def workCounts (w : ShopWorker) := premiumWorker w &&
  w.category != .formerIncludedInUniformityTest && (!w.seasonalUnderLaborRules || w.days > 120)

theorem season_changes_hours_not_premiums (w : ShopWorker)
    (seasonal : w.seasonalUnderLaborRules) (short : w.days ≤ 120) :
    workCounts w = false ∧ premiumWorker w = premiumWorker {w with days := 121} := by
  have h : ¬w.days > 120 := by omega
  constructor
  · simp [workCounts,seasonal,h]
  · rfl

/-- A calendar-year group. The return period follows the Form 8941
    positive-claim rule. Retain the first offer for the statutory reading.
    Premium totals are after federal exclusions and before state subsidies. -/
structure SmallShop where
  firstPost2013OfferIncludingPredecessors : Nat
  earlierPositiveForm8941 : Option Nat
  shopOrRecognizedException : Bool
  uniformRequiredPercentage : Option Nat
  alternativeArrangementUnderRegulations : Bool
  workers : List ShopWorker
  stateSubsidiesAndAvailableCredits : Nat
  organization501cExempt501a : Bool
  wageWithholding : Nat
  employeeMedicare : Nat
  employerMedicare : Nat
  groupEmployeeHistoryAndRatingAreaConfirmed : Bool
  deriving Repr, ToJson, FromJson

def arrangement (s : SmallShop) :=
  s.shopOrRecognizedException && (s.alternativeArrangementUnderRegulations ||
    (s.uniformRequiredPercentage.any (fun r => 5000 ≤ r && r ≤ 10000)))
def shopKnown (s : SmallShop) :=
  s.groupEmployeeHistoryAndRatingAreaConfirmed &&
    2014 ≤ s.firstPost2013OfferIncludingPredecessors &&
    s.firstPost2013OfferIncludingPredecessors ≤ s.earlierPositiveForm8941.getD 2025 &&
    !(s.earlierPositiveForm8941.any (fun y => y ≥ 2025))
def shopPeriod (s : SmallShop) := decide (s.earlierPositiveForm8941.getD 2025 ≥ 2024)
def shopGroup (s : SmallShop) : EmployerCredit.Clinic :=
  let covered := s.workers.filter premiumWorker
  let measured := s.workers.filter workCounts
  ⟨shopKnown s && arrangement s && shopPeriod s,
   measured.map ShopWorker.serviceHours, (measured.map ShopWorker.wages3121Uncapped).sum,
   (covered.map ShopWorker.employerPremiumExcludingSalaryReduction).sum,
   (covered.map ShopWorker.atHhsAreaAverage).sum, s.stateSubsidiesAndAvailableCredits,
   s.organization501cExempt501a, s.wageWithholding+s.employeeMedicare+s.employerMedicare, shopKnown s⟩

def healthBill (s : SmallShop) := EmployerCredit.shop (shopGroup s)
theorem premiums_are_net_ceiling (s : SmallShop) :
    (healthBill s).allowable + min (shopGroup s).premiumsPaid s.stateSubsidiesAndAvailableCredits
      ≤ (shopGroup s).premiumsPaid := EmployerCredit.unreimbursed_ceiling _

def shopRows (s : SmallShop) : CreditRows :=
  let a := shopGroup s
  let b := healthBill s
  let k := shopKnown s
  let has := fun p => s.workers.any p
  let small := k && b.fte ≤ 25 && b.averageRounded ≤ 66600 && arrangement s
  let applies := small && decide (shopPeriod s)
  let exempt := applies && a.taxExempt
  let hours := (a.hoursOfIncludedPersons.map (min 2080)).sum
  let count := fun (n : Nat) => clause k False (CreditEffect.count n)
  let old := fun (str : String) => [clause k True (CreditEffect.instruction str)]
  [[clause applies a.taxExempt (.dollars b.allowable),
    clause (!k) False (.review "Verify employer group, predecessors, credit-period history, worker classes and area premiums.")],
   [money applies b.initial, clause applies False (.rateBps (if a.taxExempt then 3500 else 5000))],
   [money k a.premiumsPaid],
   [money k a.sameAtAveragePremium],
   [money applies (b.initial-b.sizeReduction-b.wageReduction), money applies b.unreimbursed],
   [money applies b.sizeReduction],
   [money applies b.wageReduction],
   [note k "Use annual FTE and wage tests."],
   [note small "Eligible small employer."],
   [clause k (b.fte > 25) (.count b.fte)],
   [clause k (b.averageRounded > 66600) (.dollars b.averageRounded)],
   [note (arrangement s) "Qualifying contribution arrangement."],
   [count b.fte],
   [count hours],
   [count 2080],
   [count (hours / 2080), note (hours > 0 && hours < 2080) "Form 8941 uses one FTE."],
   [note (a.hoursOfIncludedPersons.any (fun n => n > 2080)) "Cap each employee before aggregation."],
   [note k "Use Treasury and Labor service-hour rules including nonhourly pay."],
   [fractional k a.totalCompensation b.fte],
   [money k a.totalCompensation],
   [count b.fte],
   [money k b.averageRounded],
   [note k "Apply one threshold to the wage reduction and twice it to qualification."],
   old "The threshold for 2010 through 2013 was $25,000.",
   [money k 33300],
   [note (arrangement s) "Uniform nonelective contribution at least half, or a permitted tier/billing method."],
   [note k "Seasonal disregard applies to wages and hours."],
   [note (has (fun w => premiumWorker w && w.seasonalUnderLaborRules && w.days ≤ 120))
     "Disregard wages and hours up to 120 days. Include qualifying premiums."],
   [note (has (·.seasonalUnderLaborRules)) "Labor definition covers seasonal and holiday retail work."],
   [note k "Apply employee and aggregation rules."],
   [count (s.workers.filter premiumWorker).length],
   [note (has (·.selfEmployed401c)) "Exclude §401(c)(1) employees."],
   [note (has shopShareholder) "Exclude S corporation shareholders over two percent."],
   [note (has shopOwner) "Exclude §416(i) owners over five percent."],
   [note (has (·.excludedOwnerRelationOrDependent)) "Exclude listed owner relatives and household dependents."],
   [note (has (fun w => premiumWorker w && w.category == .leasedAfterInitialYear))
     "Count eligible leased employees after initial year, excluding leasing-organization premiums."],
   [count s.firstPost2013OfferIncludingPredecessors,
    clause (k && decide (shopPeriod s)) False (.instruction "Two consecutive years from first qualifying Form 8941 claim under the regulations.")],
   [money k a.premiumsPaid, note k "Exclude salary-reduction contributions."],
   [money k a.totalCompensation],
   [note k "Single employer under §414(b), (c), (m), (o)."],
   [note k "Apply §52(c)-(e) special taxpayer and allocation rules."],
   [money exempt b.allowable, note exempt "Refundable subpart C credit."],
   [money exempt (min (b.initial-b.sizeReduction-b.wageReduction) b.unreimbursed)],
   [money exempt a.exemptPayrollTaxCeiling],
   [note (small && a.taxExempt) "Section 501(c) organization exempt under §501(a)."],
   [note exempt "Use the calendar year in which the tax year begins."],
   [money exempt a.exemptPayrollTaxCeiling],
   [money exempt s.wageWithholding],
   [money exempt s.employeeMedicare],
   [money exempt s.employerMedicare],
   [note exempt "Apply §24(d)(2)(C) wage withholding coordination."],
   old "Transition rules for 2010-2013 only.",
   old "Disregard transition years for the two-year limit.",
   old "Use transition credit and premium rules.",
   old "Rates were 35 percent taxable and 25 percent exempt.",
   old "Use §9832(b)(1) health coverage premiums.",
   old "Use the HHS state or approved substate market average.",
   old "Coverage may have been offered outside an exchange.",
   [note k "Use definitions shared with the Public Health Service Act and ACA."],
   [note k "Apply Treasury successor and anti-avoidance rules."]]

def seasonalShop (days : Nat) : SmallShop :=
  let staff := ShopWorker.mk .commonLaw false false 0 false false false 240 2300 30000 3000 3300
  let extra := { staff with seasonalUnderLaborRules := true, days, serviceHours := 1080 }
  let half := { staff with serviceHours := 1000, wages3121Uncapped := 12000 }
  ⟨2024,some 2024,true,some 5000,false,half::extra::List.replicate 10 staff,0,false,300,70,70,true⟩

theorem seasonal_and_predecessor_boundaries :
    (healthBill (seasonalShop 120)).allowable = 18000 ∧
    (healthBill (seasonalShop 121)).allowable = 16800 ∧
    (healthBill {(seasonalShop 120) with organization501cExempt501a := true}).allowable = 440 ∧
    (healthBill {(seasonalShop 120) with
      firstPost2013OfferIncludingPredecessors := 2023
      earlierPositiveForm8941 := some 2023}).allowable = 0 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
