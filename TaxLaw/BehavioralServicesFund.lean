import TaxLaw.RegionalAgencyRights
import TaxLaw.BusinessDays
import TaxLaw.IncomeDisbursements
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure SurtaxReturn where
  calendarTaxYear : Nat
  filed : Date
  original : Bool
  additional17043LiabilityCents : Nat
  deriving Repr, ToJson, FromJson
structure BehavioralFunding where
  forMonth : Date
  voterApproval20240305 : Bool
  -- Nonoverlapping cash amounts from the monthly 102 Report.
  netFTBCents : Int
  netEDDCents : Int
  recordYear : Nat
  taxReturns : List SurtaxReturn
  actualFiscalTransfersCents : Nat
  precedingTaxYearEstimateCents : Nat
  precedingFiscalYearEstimateCents : Nat
  depositsAlreadySuspendedThisFiscalYearCents : Nat
  financeDeterminationFinal : Option Date
  otherClosedDays : List Date
  remainingMHSAOnOperativeDayCents : Nat
  previouslyOwedOrEncumberedCents : Nat
  deriving Repr, ToJson, FromJson
def fundingYear (p : BehavioralFunding) := if p.forMonth.month ≥ 7 then p.forMonth.year else p.forMonth.year-1
def adjustmentLabel (p : BehavioralFunding) := fundingYear p-2
def behaviorFundOperative (p : BehavioralFunding) :=
  p.voterApproval20240305 && p.forMonth.valid && p.forMonth.stamp ≥ 20250101
def surtaxCutoff (year : Nat) : Date := ⟨year+1,10,15⟩
def returnIncludedForAdjustment (year : Nat) (r : SurtaxReturn) :=
  r.original && r.calendarTaxYear == year && r.filed.valid && r.filed.year == year+1 &&
    r.filed.stamp ≤ (surtaxCutoff year).stamp
def actualSurtaxForYear (p : BehavioralFunding) :=
  ((p.taxReturns.filter (returnIncludedForAdjustment (adjustmentLabel p))).map (·.additional17043LiabilityCents)).sum

-- Integer units of 1/10000 cent preserve the monthly rate and annual growth exactly.
def taxDifference (p : BehavioralFunding) : Int :=
  Int.ofNat (actualSurtaxForYear p*10000) - Int.ofNat (p.precedingTaxYearEstimateCents*10700)
def transferDifference (p : BehavioralFunding) : Int :=
  Int.ofNat (p.actualFiscalTransfersCents*10000) - Int.ofNat (p.precedingFiscalYearEstimateCents*10700)
def serviceFundAdjustment (p : BehavioralFunding) := taxDifference p-transferDifference p
def unpaidSuspension (p : BehavioralFunding) :=
  (-serviceFundAdjustment p).toNat-p.depositsAlreadySuspendedThisFiscalYearCents*10000
def monthlyBehavioralReceipt (p : BehavioralFunding) :=
  TaxableYear.behavioral ((p.netFTBCents+p.netEDDCents).toNat) false
def fundSuspension (p : BehavioralFunding) := min (monthlyBehavioralReceipt p) (unpaidSuspension p)
def serviceFundDeposit (p : BehavioralFunding) := monthlyBehavioralReceipt p-fundSuspension p
theorem partial_suspension_balance (p : BehavioralFunding) :
    serviceFundDeposit p + fundSuspension p = monthlyBehavioralReceipt p ∧
      fundSuspension p ≤ unpaidSuspension p := by
  unfold serviceFundDeposit fundSuspension
  omega

def agencyBusinessDeadline (afterDay : Date) (n : Nat) (closed : List Date) :=
  if afterDay.valid && closed.all Date.valid then TraderRights.businessAfter afterDay n closed
  else none
def behaviorExample : BehavioralFunding :=
  ⟨⟨2025,10,1⟩,true,200000,50000,2023,[⟨2023,⟨2024,10,15⟩,true,108000⟩,
    ⟨2023,⟨2024,10,16⟩,true,70000⟩,⟨2023,⟨2024,10,14⟩,false,60000⟩],
    118000,100000,100000,9000,some ⟨2025,2,28⟩,[],0,0⟩
theorem service_fund_signs_and_cutoff :
    let q := behaviorExample
    actualSurtaxForYear q = 108000 ∧ serviceFundAdjustment q = -100000000 ∧
    serviceFundDeposit q = 34000000 ∧ fundSuspension q = 10000000 ∧
    serviceFundAdjustment {q with actualFiscalTransfersCents := 107000} = 10000000 := by decide +kernel
theorem ten_open_days_after_final :
    agencyBusinessDeadline ⟨2025,2,28⟩ 10 [] = some ⟨2025,3,14⟩ ∧
    agencyBusinessDeadline ⟨2025,2,28⟩ 10 [⟨2025,3,10⟩] = some ⟨2025,3,17⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
