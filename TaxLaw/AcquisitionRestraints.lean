import TaxLaw.ShareLeasesAndFutureInterests
import TaxLaw.AllowanceLimits
namespace TaxLaw.CompanyGroupLaw
open Lean
open Expense (Power Purchase)
deriving instance Repr,ToJson for Power
deriving instance Repr,ToJson,FromJson for Purchase,Overhead.PersonalService

/-- 2025 acquisitions satisfying timing requirements. Use new
    attributed control by maximum of vote and value, direct or
    indirect; for the assets route measure transferor control
    *before* the transaction. The second flag denotes power to
    restore, apportion or combine subject to (c)'s restrictions. -/
def limitsOnPurchases (s : Bool) (b : Purchase) :=
    if b.newControlByVotingPowerOrValueBP>10000 then none else
    some (Expense.prohibition s b,Expense.purchase b || (!s && Expense.windingUp b))

def benefitByPurchase (b : Purchase) :=
    b.advantageOtherwiseUnavailable ∧ b.avoidancePrincipalForAcquisition ∧
       (b.unrelatedCorporateAssetWithCarryoverBasis ∨ 5000≤b.newControlByVotingPowerOrValueBP)
    deriving Decidable

def benefitByLiquidation (b : Purchase) :=
    b.advantageOtherwiseUnavailable ∧ b.avoidancePrincipalForLiquidation ∧
      b.qualifyingStockPurchaseAndNo338Or24519Election ∧ b.liquidatedWithPlanAdoptedWithinTwoYears
    deriving Decidable

theorem agency_power_for_each_event (s : Bool) (b : Purchase) (v : Power × Bool) :
    limitsOnPurchases s b=some v ↔ b.newControlByVotingPowerOrValueBP≤10000 ∧
      v.1=(if benefitByPurchase b then if s then .denySubjectToAgencyAdjustment else .mayDeny
          else if benefitByLiquidation b then .mayDeny else .none) ∧
      (v.2 ↔ benefitByPurchase b ∨ (benefitByLiquidation b ∧ ¬s)) := by
   have buy : Expense.purchase b ↔ benefitByPurchase b := by
       simp [Expense.purchase,benefitByPurchase];grind
   have sell : Expense.windingUp b ↔ benefitByLiquidation b := by
       simp [Expense.windingUp,benefitByLiquidation];grind
   rcases v with ⟨h,w⟩
   cases s <;> cases p : Expense.purchase b <;>
    simp [limitsOnPurchases,Expense.prohibition,p] <;> grind

/-- Applicable payments exclude sale/exchange gain and dividends;
    income and periods classified under §280H(f). The paid or incurred amount
    used for the minimum excludes the carry; supply a separate
    payment amount for the annual limit, including any amounts
    treated as paid in that period by the carry rule. -/
structure ProfessionalYear where
    startYear : Nat
    facts : Overhead.PersonalService
    deferralForAnnualLimit : Nat
    deriving Repr,ToJson,FromJson

def paymentReady (f : ProfessionalYear) :=
   let x := f.facts
   x.monthsDeferral>0 && x.monthsDeferral≤x.monthsYear && x.precedingMonths>0 &&
    x.precedingDeferralMonths≤x.precedingMonths && x.aggregatePrior3ATI>0 &&
    x.paidDuringDeferral≤x.allYearIncludingCarry && f.deferralForAnnualLimit≤x.allYearIncludingCarry

structure AmountsPaid where
    minimumMet : Bool
    allowedNumerator : Nat
    toNextYearNumerator : Nat
    denominator : Nat
    noNOLCarrybackEitherDirection : Bool
    deriving Repr,ToJson,DecidableEq

def ownerCost (s : Bool) (f : ProfessionalYear) : Option (Option AmountsPaid) :=
    let x := f.facts
    if !x.effective444ElectionForPSC || (s && f.startYear<1989) then some none else
    if !paymentReady f then none else
    let full := x.monthsDeferral*x.allYearIncludingCarry
    let met := Overhead.meetsMinimum x
    let take := if met then full else min full (x.monthsYear*f.deferralForAnnualLimit)
    some (some ⟨met,take,full-take,x.monthsDeferral,true⟩)

theorem deduction_or_succeeding_payment (s : Bool) (p : ProfessionalYear) (v : Option AmountsPaid) :
    let x := p.facts
    let full := x.monthsDeferral*x.allYearIncludingCarry
    ownerCost s p=some v ↔
    (v=none ∧ (¬x.effective444ElectionForPSC ∨ (s ∧ p.startYear<1989))) ∨
    (x.effective444ElectionForPSC ∧ (s → 1989≤p.startYear) ∧ paymentReady p ∧
     ∃ held, held=(if Overhead.meetsMinimum x then 0 else full-x.monthsYear*p.deferralForAnnualLimit) ∧
       v=some ⟨Overhead.meetsMinimum x,full-held,held,x.monthsDeferral,true⟩) := by
   dsimp only
   cases k : Overhead.meetsMinimum p.facts <;> simp [ownerCost,k] <;> grind

def serviceCase (paid : Nat) : ProfessionalYear :=
   ⟨2025,⟨true,paid,30000,60000,3,12,3,12,52000,260000,120000⟩,paid⟩
end TaxLaw.CompanyGroupLaw
