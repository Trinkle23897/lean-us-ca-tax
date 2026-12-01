import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalOrdinaryInterest
import TaxLaw.CheckFederalInvestedInterest
import TaxLaw.CheckFederalHomeInterest
import TaxLaw.CheckFederalCarDeductions
import TaxLaw.CheckFederalIssuerDiscount
import TaxLaw.CheckFederalInterestAllocation

namespace TaxLaw.CheckFederalInterest
open Lean StatutoryCheck

inductive Facts where
  | debt (q : CheckFederalOrdinaryInterest.Facts)
  | investments (q : CheckFederalInvestedInterest.Facts)
  | mortgage (q : CheckFederalHomeInterest.Loans)
  | autoLoan (q : CheckFederalCarDeductions.ReturnType) (payments : List CheckFederalCarDeductions.Tranche)
  | originalDiscount (q : CheckFederalIssuerDiscount.Facts)
  | business (q : CheckFederalInterestLimit.Year)
  | allocations (q : CheckFederalInterestLimit.Year) (shares : CheckFederalInterestAllocation.Owners)
  | partnershipTransfer (q : CheckFederalPartnerInterest.Transfer)
  deriving Repr, ToJson, FromJson

inductive Result where
  | debt (value : CheckFederalOrdinaryInterest.Amount)
  | investments (value : CheckFederalInvestedInterest.Worksheet)
  | mortgage (value : CheckFederalHomeInterest.ScheduleA)
  | autoLoan (value : CheckFederalCarDeductions.Schedule)
  | originalDiscount (value : CheckFederalIssuerDiscount.Amount)
  | business (value : CheckFederalInterestLimit.Result)
  | allocations (value : List CheckFederalInterestAllocation.Entry)
  | partnershipTransfer (value : CheckFederalPartnerInterest.Settlement)
  deriving Repr, DecidableEq, ToJson

def attach {T : Type} (wrap : T → Result) : Outcome T → Outcome Result
  | .needs q => .needs q
  | .outside => .outside
  | .ordinary a => .ordinary (wrap a)
  | .special a => .special (wrap a)

def run : Facts → Outcome Result
  | .debt x => attach .debt (CheckFederalOrdinaryInterest.run x)
  | .investments x => attach .investments (CheckFederalInvestedInterest.run x)
  | .mortgage x => attach .mortgage (CheckFederalHomeInterest.run x)
  | .autoLoan x p => attach .autoLoan (CheckFederalCarDeductions.run x p)
  | .originalDiscount x => attach .originalDiscount (CheckFederalIssuerDiscount.run x)
  | .business x => attach .business (CheckFederalInterestLimit.run x)
  | .allocations x p => attach .allocations (CheckFederalInterestAllocation.run x p)
  | .partnershipTransfer x => attach .partnershipTransfer (CheckFederalPartnerInterest.run x)

def law : Facts → Outcome Result → Prop
  | .debt x,y => ∃ t, CheckFederalOrdinaryInterest.law x t ∧ y = attach .debt t
  | .investments x,y => ∃ t, CheckFederalInvestedInterest.law x t ∧ y = attach .investments t
  | .mortgage x,y => ∃ t, CheckFederalHomeInterest.law x t ∧ y = attach .mortgage t
  | .autoLoan x p,y => ∃ t, CheckFederalCarDeductions.law x p t ∧ y = attach .autoLoan t
  | .originalDiscount x,y => ∃ t, CheckFederalIssuerDiscount.law x t ∧ y = attach .originalDiscount t
  | .business x,y => ∃ t, CheckFederalInterestLimit.law x t ∧ y = attach .business t
  | .allocations x p,y => ∃ t, CheckFederalInterestAllocation.law x p t ∧ y = attach .allocations t
  | .partnershipTransfer x,y => ∃ t, CheckFederalPartnerInterest.law x t ∧ y = attach .partnershipTransfer t

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ law x y := by
  cases x <;> simp only [run,law,
    ← CheckFederalOrdinaryInterest.agrees,
    ← CheckFederalInvestedInterest.agrees,
    ← CheckFederalHomeInterest.agrees,
    ← CheckFederalCarDeductions.agrees,
    ← CheckFederalIssuerDiscount.agrees,
    ← CheckFederalInterestLimit.agrees,
    ← CheckFederalInterestAllocation.agrees,
    ← CheckFederalPartnerInterest.agrees,
    exists_eq_left'] <;> exact eq_comm

def interest : Rule := rule law run agrees
  (.autoLoan (.linked CheckFederalStandard.disaster) [CheckFederalCarDeductions.paid])

end TaxLaw.CheckFederalInterest
