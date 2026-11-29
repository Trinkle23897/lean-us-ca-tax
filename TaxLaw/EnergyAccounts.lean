import TaxLaw.ElectricUse
namespace TaxLaw.Utilities
open SourceReading Procedure Merchants Lean
def allocate (collected principal tax : Nat) := apportion (min collected (principal+tax)) [principal,tax]
def writtenOff (charge gaap previous recovered : Nat) :=
 let allowed := min gaap charge
 (allowed,min previous allowed,min recovered allowed)
theorem worthless_limit (liability validChargeOff previouslyPaid recovered : Nat) :
 (writtenOff liability validChargeOff previouslyPaid recovered).2.1 ≤ previouslyPaid ∧
 (writtenOff liability validChargeOff previouslyPaid recovered).2.1 ≤ liability := by
 unfold writtenOff; simp; omega
def notice_40020 : Article "CA:40020" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Bool =>
    let (d,separatelyStated,printedRateNotice,firstNoticeAndApplicableRateChange) := q
    separatelyStated || printedRateNotice || (d.stamp<19760101 && firstNoticeAndApplicableRateChange))⟩
def debt_40021 : Article "CA:40021" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (required,excess,returned) := q
    required+(excess-returned))⟩
def payment_40022 : Article "CA:40022" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (collected,principal,tax) := q
    allocate collected principal tax)⟩
def chargedOff_40023 : Article "CA:40023" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (imposed,worthlessGaapCharge,previouslyPaid,surchargeRecovered) := q
    writtenOff imposed worthlessGaapCharge previouslyPaid surchargeRecovered)⟩
def authorization_40024 : Article "CA:40024" :=
  ⟨CivicProperty.institution "No Public Utilities Commission authorization required to comply with this part."⟩
def billing_40025 : Article "CA:40025" :=
  ⟨onFacts (fun begins : Date => begins.stamp≥19830701)⟩
def register_40035 : Article "CA:40035" :=
  ⟨onFacts (fun utilitySellsForInStateConsumption : Bool => utilitySellsForInStateConsumption)⟩
def security_40036 : Article "CA:40036" :=
  ⟨onFacts (fun q : Nat × Nat × Option Date × Bool =>
    let (estimatedAverageQuarterLiability,compliantMonths,discontinued,cashOrInsuredDepositApplied) := q
    (2*estimatedAverageQuarterLiability,compliantMonths≥36,if cashOrInsuredDepositApplied then discontinued else none))⟩
def registers_40172 : Article "CA:40172" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (engagedUtilityInState,boardFormMet) := q
    engagedUtilityInState && !boardFormMet)⟩
def readings_40173 : Article "CA:40173" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (utility,adequateMetersAndRecords) := q
    utility && !adequateMetersAndRecords)⟩
def exam_40174 : Article "CA:40174" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (authority,listedElectricalActivity,necessary) := q
    authority && listedElectricalActivity && necessary)⟩
def supplement_40175 : Article "CA:40175" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (engaged,additionalReportRequired) := q
    engaged && additionalReportRequired)⟩
def fund_40181 : Article "CA:40181" :=
  ⟨CivicProperty.institution "Transmit payments to Treasurer for Energy Resources Surcharge Fund."⟩
def balance_40182 : Article "CA:40182" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (controllerOrder,fund,refunds) := q
    if controllerOrder then some (min fund refunds,fund-refunds) else none)⟩
def reports_40186 : Article "CA:40186" :=
  ⟨onFacts (fun requiredFailureOrFalseOffenses : Nat => 500*requiredFailureOrFalseOffenses)⟩
def felony_40187 : Article "CA:40187" :=
  ⟨Stamped.enhanced_30480.rule⟩
def evidence_40191 : Article "CA:40191" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (certificateByBoardOrEmployee,mailingOrPersonalRequiredNotice) := q
    certificateByBoardOrEmployee && mailingOrPersonalRequiredNotice)⟩
end TaxLaw.Utilities
