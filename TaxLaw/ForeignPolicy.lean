import TaxLaw.CarrierSuit
namespace TaxLaw.Insurers
open Lean SourceReading

inductive Document where
  | casualty | indemnityBond | lifeSicknessAccidentOrAnnuity | reinsurance
  deriving Repr, DecidableEq, ToJson, FromJson
structure PaidPolicy where
  kind : Document
  premiumPaidCents : Nat
  foreignInsurerIncludingBondGuarantor : Bool
  governmentOrEntityWithTaxingPower : Bool
  domesticInsuredAndAtLeastPartlyUSRisk : Bool
  foreignInsuredUSBusinessAndUSRisk : Bool
  lifeOrPersonalRiskOfCitizenOrResident : Bool
  reinsuresUnderlying4371Contract : Bool
  foreignToForeignWithinRevRul2016_3 : Bool
  effectivelyConnected : Bool
  exemptFrom882aByTreaty : Bool
  treatyExciseExemptionEstablished : Bool
  qualifiesForRequiredFederalBondException : Bool
  coveredExportExemptionOrOtherOverride : Bool
  deriving Repr, ToJson, FromJson
def coveredRisk (p : PaidPolicy) := match p.kind with
  | .casualty | .indemnityBond => p.domesticInsuredAndAtLeastPartlyUSRisk || p.foreignInsuredUSBusinessAndUSRisk
  | .lifeSicknessAccidentOrAnnuity => p.lifeOrPersonalRiskOfCitizenOrResident
  | .reinsurance => p.reinsuresUnderlying4371Contract
def foreignInstrument (p : PaidPolicy) :=
  p.foreignInsurerIncludingBondGuarantor && !p.governmentOrEntityWithTaxingPower && coveredRisk p
def section4373Exception (p : PaidPolicy) :=
  (p.effectivelyConnected && !p.exemptFrom882aByTreaty) ||
    (p.kind == .indemnityBond && p.qualifiesForRequiredFederalBondException)
def exceptions4371 (p : PaidPolicy) :=
  section4373Exception p || p.treatyExciseExemptionEstablished || p.coveredExportExemptionOrOtherOverride ||
    (p.kind == .reinsurance && p.foreignToForeignWithinRevRul2016_3)
def perDollarCents : Document → Nat
  | .casualty | .indemnityBond => 4
  | _ => 1
def foreignExcise (p : PaidPolicy) :=
  if foreignInstrument p && !exceptions4371 p then
    perDollarCents p.kind * ((p.premiumPaidCents+99)/100) else 0

def premiumsAbroad : Article "US:4371" :=
  ⟨checked foreignInstrument exceptions4371 (fun p => perDollarCents p.kind*((p.premiumPaidCents+99)/100))
    (fun _ => 0) foreignExcise (by intro p h; by_cases t : exceptions4371 p <;> simp [foreignExcise,h,t])⟩
def overseasRisks : Article "US:4372" := ⟨direct (fun _ => true) foreignInstrument⟩
def exemptionConnected : Article "US:4373" := ⟨direct foreignInstrument section4373Exception⟩

def pays4374 (makesSignsIssuesSellsOrForUseOrBenefit unitedStatesAgencyOrInstrumentality : Bool) :=
  makesSignsIssuesSellsOrForUseOrBenefit && !unitedStatesAgencyOrInstrumentality
def exciseObligation : Article "US:4374" :=
  ⟨direct (fun p : Bool × Bool => pays4374 p.1 p.2) (fun _ => "pay on return, subject to payer order")⟩

inductive Motor where
  | notInterstate | headquartersHere | headquartersOutsideAndBranchHere | other
  deriving Repr, ToJson, FromJson
structure Placement where
  effectiveOrRenewalYYYYMMDD : Nat
  californiaHomeState : Bool
  insuredEffectsNonadmittedChapter6 : Bool
  dueOrPaid1775_5 : Bool
  governedBy1760_5 : Bool
  dueOrPaid132 : Bool
  allPremiumCentsPaidOrPayableGroup : Nat
  motorTransit : Motor
  outOfStateOperationsCents : Nat
  outOfStateOperationsTaxedByOtherStatesCents : Nat
  deriving Repr, ToJson, FromJson
def directPlacement (p : Placement) :=
  p.effectiveOrRenewalYYYYMMDD ≥ 19940101 && p.californiaHomeState &&
  p.insuredEffectsNonadmittedChapter6 && !p.dueOrPaid1775_5 && !p.governedBy1760_5 && !p.dueOrPaid132
def motorReduction (p : Placement) := match p.motorTransit with
  | .headquartersHere => p.outOfStateOperationsTaxedByOtherStatesCents
  | .headquartersOutsideAndBranchHere => p.outOfStateOperationsCents
  | _ => 0
def directPremium (p : Placement) :=
  if directPlacement p then p.allPremiumCentsPaidOrPayableGroup - motorReduction p else 0
def priorityOtherDebt (collection otherDue nonadmittedDue : Nat) :=
  (min collection otherDue,min (collection-otherDue) nonadmittedDue,collection-otherDue-nonadmittedDue)

def nonadmittedName : Article "CA:13201" :=
  ⟨direct (fun underThisPart : Bool => underThisPart) (fun _ => "Nonadmitted Insurance Tax Law")⟩
def nonadmittedPayer : Article "CA:13203" :=
  ⟨direct (fun _ => true) (fun x : Bool × Placement => x.1 && directPlacement x.2)⟩
def preference : Article "CA:13221" :=
  ⟨direct (fun p : Nat × Nat × Nat => p.2.2 > 0 && p.2.1 > 0)
    (fun p => priorityOtherDebt p.1 p.2.1 p.2.2)⟩
def surplusFund : Article "CA:13222" :=
  ⟨direct (fun _ => true) (fun isRefund : Bool =>
     if isRefund then "draw from Insurance Tax Fund" else "Treasurer deposits in Insurance Tax Fund")⟩

theorem covered_by_broker (p : Placement) (paid : p.dueOrPaid1775_5) : directPremium p = 0 := by
  simp [directPremium,directPlacement,paid]
theorem treaty_layers (p : PaidPolicy) (conn : p.effectivelyConnected) (bond : p.kind ≠ .indemnityBond) :
    section4373Exception p = !p.exemptFrom882aByTreaty ∧
    (p.treatyExciseExemptionEstablished → foreignExcise p = 0) := by
  constructor
  · simp [section4373Exception,conn,bond]
  · intro waived; simp [foreignExcise,exceptions4371,waived]
theorem priorities_balance (money other tax : Nat) :
    let r := priorityOtherDebt money other tax
    (money ≤ other → r.2.1 = 0) ∧ r.1+r.2.1+r.2.2 = money := by
  simp only [priorityOtherDebt]; omega

end TaxLaw.Insurers
