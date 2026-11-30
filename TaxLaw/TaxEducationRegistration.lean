import TaxLaw.StatePreparerSanctions
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure CtecRegistration where
  requiredByBPC22253 : Bool
  failedRegistration : Bool
  reasonableCause : Bool
  willfulNeglect : Bool
  firstFailure : Bool
  penaltyNoticeMailed : Date
  proofReceivedByFTB : Option Date
  annualAppropriation : Bool
  firstYearCostAgreement : Bool
  annualReimbursementAgreement : Bool
  firstYearCostsIncludingSystemsAndLaborCents : Nat
  firstYearPaymentReceivedCents : Nat
  deriving Repr, ToJson, FromJson
def appropriationFundsPenalty (p : CtecRegistration) :=
  p.penaltyNoticeMailed.year ≥ 2006 && p.annualAppropriation
def registrationFunding (p : CtecRegistration) :=
  appropriationFundsPenalty p || (p.firstYearCostAgreement && p.annualReimbursementAgreement &&
    p.firstYearPaymentReceivedCents ≥ p.firstYearCostsIncludingSystemsAndLaborCents)
def proofDeadline90 (p : CtecRegistration) := California.Statute.plusDays 90 p.penaltyNoticeMailed
def timelyRegistrationCure (p : CtecRegistration) :=
  p.proofReceivedByFTB.any (withinProgram p.penaltyNoticeMailed (proofDeadline90 p))
def ctecPenalty (p : CtecRegistration) : Nat :=
  if p.requiredByBPC22253 && p.failedRegistration && p.penaltyNoticeMailed.valid then
    100 * Preparers.registration (registrationFunding p) p.firstFailure
      (p.reasonableCause && !p.willfulNeglect) (timelyRegistrationCure p)
  else 0
structure BreachCount where
  failures : Nat
  reasonableCauseWithoutWillfulNeglect : Nat
  deriving Repr, ToJson, FromJson
def unexcusedBreaches (p : BreachCount) := p.failures - p.reasonableCauseWithoutWillfulNeglect
structure PreparationBreaches where
  copy18625CalendarYear : BreachCount
  identifier18624CalendarYear : BreachCount
  copyOrList18625ReturnPeriod : BreachCount
  eFilingDeclaration18621_5SamePeriod : BreachCount
  benefitDiligenceFailures6695g : Nat
  registration : CtecRegistration
  deriving Repr, ToJson, FromJson
def caPreparationFee (k : Preparers.Duty) (n : Nat) := 100*(Preparers.fee false ⟨k,n⟩).getD 0
def preparationBreachRows (src : String) (p : PreparationBreaches) : Plan Effect :=
  let c := p.registration
  let applies := c.requiredByBPC22253 && c.failedRegistration && c.penaltyNoticeMailed.valid
  let rate := ctecPenalty c
  let first := applies && c.firstFailure
  let cost := c.firstYearCostsIncludingSystemsAndLaborCents
  let amount := fun k n => [clause True False (Effect.cents (caPreparationFee k n))]
  let row := directRow
  ⟨src,[
    row true "Apply separate statutory limits to unexcused preparer failures.",
    amount .copy (unexcusedBreaches p.copy18625CalendarYear),
    amount .identification (unexcusedBreaches p.identifier18624CalendarYear),
    amount .retain (unexcusedBreaches p.copyOrList18625ReturnPeriod + unexcusedBreaches p.eFilingDeclaration18621_5SamePeriod),
    row (applies && c.reasonableCause && !c.willfulNeglect) "Registration penalty excused.",
    [clause first False (.deadline (proofDeadline90 c)),clause first False (.cents rate)] ++
      row (first && timelyRegistrationCure c) "Waive first penalty upon timely proof.",
    [clause (applies && !first) False (.cents rate)],
    row (applies && !registrationFunding c) "Cannot impose the registration penalty without qualifying funding.",
    row (appropriationFundsPenalty c) "FTB annual appropriation covering costs.",
    row c.firstYearCostAgreement "CTEC agreement covers all first-year implementation costs.",
    row c.annualReimbursementAgreement "Agreement covers annual reimbursement.",
    row (c.firstYearCostAgreement && c.firstYearPaymentReceivedCents ≥ cost) "FTB received full first-year funding.",
    amount .diligence p.benefitDiligenceFailures6695g,
    row true "No IRC section 6695(h) inflation adjustment."]⟩
def registrationNoticeCase : CtecRegistration :=
  ⟨true,true,false,false,true,⟨2025,4,1⟩,some ⟨2025,6,30⟩,false,true,true,100100,100100⟩
def filingDefects : PreparationBreaches := ⟨⟨503,2⟩,⟨1,0⟩,⟨4,1⟩,⟨3,0⟩,2,registrationNoticeCase⟩
theorem funding_and_ninetieth_day :
    let q := registrationNoticeCase
    let late := {q with proofReceivedByFTB := some ⟨2025,7,1⟩}
    ctecPenalty q = 0 ∧ ctecPenalty late = 250000 ∧
    ctecPenalty {late with firstYearPaymentReceivedCents := 100099} = 0 ∧
    ctecPenalty {q with firstFailure := false} = 500000 ∧
    caPreparationFee .copy 501 = 2500000 := by decide +kernel
end TaxLaw.StateProcedureLaw
