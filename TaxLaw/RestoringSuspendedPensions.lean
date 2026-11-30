import TaxLaw.QualificationThroughCoverage
import TaxLaw.InsolventMultiemployer

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw California

structure InsolventPayouts where
  finding : Insolvency
  forecast : Comparison
  resourcesForYear : Nat
  paidDuringYear : Nat
  determinedInWritingByYearEnd : Bool
  insufficientNextYear : Bool
  deriving Repr, ToJson, FromJson

/-- Totals restated for the same plan year and pay-status cohort. -/
def restorationOwed418 (x : InsolventPayouts) : Option (Nat × Nat) := do
  let p := x.finding
  guard (insolvent p && !p.operatingUnder432e9 && p.totalUnderPlan ≥ p.basic &&
    x.paidDuringYear ≤ p.totalUnderPlan)
  let canPay := min p.totalUnderPlan x.resourcesForYear
  let arrears := min p.resourceLevel canPay - x.paidDuringYear
  let excess := if x.determinedInWritingByYearEnd then canPay-max p.resourceLevel x.paidDuringYear else 0
  return (arrears,excess)

def resourceForecastRows (x : InsolventPayouts) : List Finding :=
  let p := x.finding
  let test := forecastDue x.forecast
  let critical := x.forecast.criticalNow
  let risk := critical && (x.insufficientNextYear || x.forecast.adverseFiveYearProjectionNotReversed)
  let now := insolvent p
  let operating := now && !p.operatingUnder432e9
  let relief := (payments418 p).bind id
  let level := p.resourceLevel
  let catchUp := restorationOwed418 x
  let uniform := instructionIf operating
  let notify := instructionIf risk
  whenPlanApplies p.multiemployer [optionalAmount (relief.bind (·.defaultSuspension)) ++ instructionIf (operating && p.alternativeProcedurePrescribed) "Use PBGC alternative." ++ reviewIf (payments418 p).isNone "Verify plan and basic benefit totals.",
   instructionIf true "Determine for each plan year.",
   instructionIf now "Insufficient resources when due or statutory insolvency determination.",
   amountIf now level ++ instructionIf now "Highest sustainable monthly level expressed for this pay-status year.",
   amountIf true x.resourcesForYear ++ instructionIf true "Cash, marketable assets, contributions, withdrawal receipts and earnings less reasonable administration.",
   instructionIf now "Insolvency year.",
   instructionIf (critical && operating) "Write reasonable benefit and resource forecasts.",
   uniform "Substantially uniform proportions with prescribed equitable negotiated and contribution adjustments.",
   uniform "Define pay cohort for uniform reduction.",
   uniform "Identify persons in pay status.",
   uniform "Base-year end participant or beneficiary paid specified retirement or survivor benefit during year.",
   uniform "Include other eligible beneficiaries as prescribed.",
   uniform "Select base plan year.",
   uniform "Last ending at least six months before relevant agreement effective date.",
   uniform "Without such agreement last ending at least twelve months before year begins.",
   uniform "Require relevant collective bargaining agreement.",
   uniform "In effect at least six months of year.",
   uniform "Effective no more than 36 months by year-end.",
   uniform "Earliest relevant agreement effective date governs.",
   amountIf (operating && level<p.basic) (p.totalUnderPlan-p.basic) ++ uniform "On written level below basic suspend all nonbasic benefits.",
   optionalAmount (catchUp.map Prod.snd) ++ uniform "Distribute year-end written excess to insolvency-year payees.",
   amountIf operating (min p.totalUnderPlan (x.resourcesForYear-level)),
   optionalAmount (catchUp.map Prod.fst) ++ uniform "Pay arrears up to level to extent resources permit.",
   uniform "No further retroactive liability for suspended amounts.",
   instructionIf test.1 "Compare assets with annual benefits." ++ instructionIf test.2 "At most three times benefits. Forecast five years, annually retest unresolved adverse projection.",
   instructionIf (critical && x.insufficientNextYear) "Disclose next-year insufficiency finding to interested parties.",
   instructionIf (critical && now) "Fix written resource and basic levels three months before year.",
   instructionIf critical "Use regulatory available asset valuation.",
   notify "Possible insolvency triggers notice.",
   notify "Notify Treasury and ERISA §101(f)(1) parties.",
   notify "Explain potential suspension.",
   instructionIf (critical && now) "Notify Treasury, PBGC, named parties, participants and beneficiaries two months before year.",
   instructionIf (relief.any (·.notifyIfNoGreaterThanBasic)) "Notify PBGC when level anticipated no greater than basic.",
   instructionIf critical "Use PBGC procedures and Treasury rules for Treasury notice.",
   instructionIf critical "PBGC may adjust determination or filing time.",
   instructionIf (relief.any (fun r => r.assistance == .mayApply)) "May seek PBGC monthly assistance.",
   instructionIf (relief.any (fun r => r.assistance == .mustApply)) "Must apply under ERISA §4261.",
   instructionIf now "Account for assistance and repayment as prescribed.",
   instructionIf p.operatingUnder432e9 "§432(e)(9) displaces suspension and subsection (c), preserving other duties."]

def resourcesAvailableAtEnd (level : Nat) : InsolventPayouts :=
  ⟨troubleAt level,⟨true,true,0,true,900000,300000⟩,290000,220000,true,true⟩

theorem recovery_does_not_pay_basic_twice :
    restorationOwed418 (resourcesAvailableAtEnd 250000) = some (30000,40000) ∧
    restorationOwed418 (resourcesAvailableAtEnd 180000) = some (0,70000) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
