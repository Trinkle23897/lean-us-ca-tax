import TaxLaw.ResidentDates
import TaxLaw.CaliforniaIncomeThresholds
import TaxLaw.LegacyPlanBasis

/-! TY 2025. RTC §§17014(d), 17951, 17952, 17955, 18501. FTB Pub. 1031
    (2025) pp. 3–4. One U.S. resident under 65, single, independent and
    without dependents. Only unprotected wages and a direct common-stock
    gain, in whole dollars. No basis differences, adjustments or special
    filing requirements. No Article 2 apportionment of business income. -/
namespace TaxLaw.CaliforniaFiling
open Assess

/-- RTC §17955(b). 'businessLink' requires a related California
    business of the nonresident or an entity in which they have an
    interest, principally distinct from investing. 'workingCapital'
    refers to purchase with working capital of a local business
    in which the nonresident has an interest. -/
def commonStock (brokerOnly businessLink workingCapital : Bool) : Situs.Investment :=
  ⟨.listed .stockOrConvertible, .direct brokerOnly, .long, businessLink, workingCapital⟩

/-- Nonresident gain. A broker-only connection is tested with respect to
    the securities. An exception to §17955 still leaves §17952 to apply. -/
theorem direct_stock (gain : Nat) (x : Situs.Intangible) (b l w : Bool) :
    Situs.share gain false x (commonStock b l w) > 0 ↔ 0 < gain ∧
      (b = false ∨ l = true ∨ w = true) ∧
      (x.businessSitus = true ∨ (x.localTradesOrBrokerOrders = true ∧
        x.regularSystematicContinuousBusiness = true ∧ x.profitOrGainFromThatActivity = true)) := by
  rw [Situs.investor_priority, ← Situs.irrespective_of_situs]
  simp [Situs.excluded, Situs.eligible, Situs.business, commonStock, Situs.passes, Situs.qualifying]
  grind

/-- Pub. 1031 p. 3. Only positive items here, so no loss or adjustment
    can hide California income. The two thresholds use worldwide dollars. -/
def thresholds (resident : Bool) (ca world : Nat) : CodeConstructionLaw.HouseholdThreshold :=
  ⟨resident || 0 < ca, false, false, false, 0, world, world, 0, 0, none⟩

theorem single_filing (resident : Bool) (ca world : Nat) :
    CodeConstructionLaw.duty18501 (thresholds resident ca world) = true ↔
      (resident = true ∨ 0 < ca) ∧ 18353 < world := by
  simp [CodeConstructionLaw.duty18501, CodeConstructionLaw.combineReturns,
        thresholds, Returns.overState, Returns.limits, Returns.adjustment]
  omega

theorem nonresident_filing (outside localWages gain : Nat) (x : Situs.Intangible) (b l w : Bool) :
    let ca := localWages + (Situs.share gain false x (commonStock b l w)).toNat
    CodeConstructionLaw.duty18501 (thresholds false ca (outside + localWages + gain)) = true ↔
      18353 < outside + localWages + gain ∧ (0 < localWages ∨
        (0 < gain ∧ (b = false ∨ l = true ∨ w = true) ∧
          (x.businessSitus = true ∨ (x.localTradesOrBrokerOrders = true ∧
            x.regularSystematicContinuousBusiness = true ∧ x.profitOrGainFromThatActivity = true)))) := by
  dsimp only
  rw [single_filing, ← direct_stock]
  simp
  omega

/-- July 4, 2024 through December 31, 2025 under one employment
    contract. August 1 through September 14, 2025 spent in California.
    All other facts are fixed, but either year's intangible income can
    defeat the safe harbor. Units in the annual test are cents. -/
def contract (prior current : Int) : Absence :=
  {observed 4 false prior with allYears := [⟨2024,[],prior⟩,⟨2025,[hereDays false],current⟩]}

set_option maxRecDepth 50000 in
theorem contract_limits (prior current : Int) :
    usable (contract prior current) = true ↔ prior ≤ 20000000 ∧ current ≤ 20000000 := by
  have complete : completeAbsence (contract prior current) = true := by
    change completeAbsence (contract 0 0) = true
    decide +kernel
  rw [all_calendar_years]
  simp only [Uninterrupted, complete, true_and]
  have count : (Days.mk ⟨2024,7,4⟩ ⟨2025,12,31⟩).count = 546 := calendar_edges.1
  simp [contract, observed, calendar_edges.2.1, count]

/-- The single local dollar is a wage adjustment recognized on the
    visit for prior California services. Total wages stay at $100,000.
    Only the broker connects the long-term stock gain to California.
    The standard deduction exceeds paid itemizable expenses. -/
def stockYear (prior : Int) (gain : Nat) (oneLocalDollar : Bool)
    (purpose : Option Bool) : Employment :=
  let a := Assignment.employed (contract prior (100 * gain))
  let span (d : Days) (here : Bool) :=
    {temporary d here a with temporaryAbsentOrPresentOnAllTheFacts := purpose}
  let w := if oneLocalDollar then 1 else 0
  let sale := ResidencyFlow.Payment.portfolio gain ⟨false,true,false,true⟩ (commonStock true false false)
  {threeTrips 4 false 0 with daysEarning := [
    ⟨span firstBlock false,[.wage 57500 ⟨0,115⟩ .notProtected]⟩,
    ⟨span (hereDays false) true,
      if oneLocalDollar then [.wage 1 ⟨1,1⟩ .notProtected] else []⟩,
    ⟨span (lastBlock false) false,[.wage (42500-w) ⟨0,75⟩ .notProtected,sale]⟩]}

structure FilingResult where
  resident : Bool
  worldAGI : Int
  californiaAGI : Int
  federalTax : Int
  californiaTax : Int
  file18501 : Bool
  deriving DecidableEq, Repr

/-- This return has whole-dollar, nonnegative sources and no adjustments;
    here source AGI also measures source income. -/
def returnOutcome (prior : Int) (gain : Nat) (oneLocalDollar : Bool)
    (purpose : Option Bool) : Option FilingResult :=
  (workYear (stockYear prior gain oneLocalDollar purpose)).toOption.map fun v =>
    let ca := v.sourced.taxes.california
    let us := v.sourced.taxes.federal.line
    let here := v.sourced.findings.all (·.resident)
    let due := CodeConstructionLaw.duty18501 (thresholds here ca.source.agi.toNat ca.worldAGI.toNat)
    ⟨here, ca.worldAGI, ca.source.agi, us.netTax, ca.netTax, due⟩


set_option maxRecDepth 100000

theorem nonresident_one_dollar :
    returnOutcome 0 200000 false none = some ⟨false, 300000, 0, 47255, 0, false⟩ ∧
    returnOutcome 0 200000 true none = some ⟨false, 300000, 1, 47255, 0, true⟩ := by
  decide +kernel

/-- Outside the harbor the ordinary facts must settle whether the
    absence itself is temporary. Keep all money amounts the same. -/
theorem missed_harbor :
    returnOutcome 0 200001 false none = none ∧
    returnOutcome 0 200001 false (some false) = some ⟨false, 300001, 0, 47255, 0, false⟩ ∧
    returnOutcome 0 200001 false (some true) = some ⟨true, 300001, 300001, 47255, 23775, true⟩ ∧
    returnOutcome 20000001 200000 false none = none := by decide +kernel

/-- Independent whole-dollar check. 1040 tax table on $84,250,
    capital gain worksheet and Form 8960. California uses Schedule X
    and the 540 line 32 worksheet for the $153 exemption credit. -/
theorem resident_worksheets :
    let ordinary := (10 * 11925 + 12 * (48475 - 11925) + 22 * (84275 - 48475) + 50) / 100
    let us := ordinary + (200001 * 15 + 50) / 100 + (100001 * 38 + 500) / 1000
    let ca := (3201970 + 93 * (300001 - 5706 - 72724) + 500) / 1000
    let credit := 153 - 6 * ((300001 - 252203 + 2499) / 2500)
    (ordinary, us, ca, credit) = (13455, 47255, 23808, 33) ∧
    (workYear (stockYear 0 200001 false (some true))).toOption.map (fun v =>
      let tax := v.sourced.taxes
      (tax.federal.line.amt, tax.california.amt, tax.netTax)) =
      some (0, 0, ((us + ca - credit : Nat) : Int)) := by decide +kernel

#print axioms direct_stock
#print axioms single_filing
#print axioms nonresident_filing
#print axioms contract_limits
#print axioms nonresident_one_dollar
#print axioms missed_harbor
#print axioms resident_worksheets

section IRA
open RetirementLaw

/-- Worksheet I in FTB Pub. 1005 (2025), pp. 7–8. Ordinary traditional
    IRAs use one worksheet per owner. Post-1986 federal basis has already
    been taken into account in the owner's taxable distributions. Assume
    post-1986 treatment agrees in California. 'prior' applies to this
    owner across accounts. The unit is one dollar. -/
structure Account where
  spouse : Bool
  contributions : List ContributionCost
  taxable : Nat

def ownerIRAs (spouse : Bool) (accounts : List Account) (prior : Nat) : Unreturned :=
  let owned := accounts.filter (·.spouse == spouse)
  ⟨owned.flatMap (·.contributions), (owned.map (·.taxable)).sum, prior, true⟩

theorem owner_worksheet (spouse : Bool) (accounts : List Account) (prior : Nat) :
    let q := ownerIRAs spouse accounts prior
    let cost := originalCost .ira q
    let current := q.federallyIncludible
    let used := min (cost - prior) current
    extraBalance .ira q =
      if cost < prior then none else some ⟨current - used, used, cost - prior - used⟩ := by
  have amount (f c : Nat) : Pension.recover f c =
      ⟨f - min c f, min c f, c - min c f⟩ := by
    simp [Pension.recover]
    omega
  have key : (ownerIRAs spouse accounts prior).onePlanAndExtraOnly = true := rfl
  have paid : (ownerIRAs spouse accounts prior).priorReductions = prior := rfl
  dsimp only
  by_cases tooMuch : originalCost .ira (ownerIRAs spouse accounts prior) < prior
  all_goals simp [extraBalance, key, paid, tooMuch, amount]

theorem spouse_accounts_separate (spouse : Bool) (accounts : List Account) (prior : Nat)
    (other : Account) (h : other.spouse ≠ spouse) :
    extraBalance .ira (ownerIRAs spouse (other :: accounts) prior) =
      extraBalance .ira (ownerIRAs spouse accounts prior) := by
  simp [ownerIRAs, h]

theorem different_accounts :
    let basis : Account := ⟨false, [⟨.ira, 1986, .ira17272a, 1000⟩], 0⟩
    let draw : Account := ⟨false, [], 800⟩
    let family := [basis, {draw with spouse := true}]
    extraBalance .ira (ownerIRAs false [basis, draw] 0) = some ⟨0, 800, 200⟩ ∧
    extraBalance .ira (ownerIRAs false family 0) = some ⟨0, 0, 1000⟩ ∧
    extraBalance .ira (ownerIRAs true family 0) = some ⟨800, 0, 0⟩ := by decide +kernel

#print axioms owner_worksheet
#print axioms spouse_accounts_separate
#print axioms different_accounts
end IRA

end TaxLaw.CaliforniaFiling
