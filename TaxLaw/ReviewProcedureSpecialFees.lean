import TaxLaw.ReviewProcedureCommon
import TaxLaw.RegulatedTradeBonds
import TaxLaw.ExcisePeriodExtensions
import TaxLaw.HazardousFeeArrears
import TaxLaw.FuelAndSalesOffenses

namespace TaxLaw.ReviewProcedure
open Lean StateProcedureLaw
open California (Date)

def securityBalance (tobacco : Bool) (q : TreasuryDeposit) : Option (Nat × Nat) := do
  guard (q.accountUnderPart && (!tobacco || q.distributor))
  let certified ← q.boardCertificateReceivedCents
  let covered := availableToTreasurer q
  return (covered,certified-covered)

def securityTerms (tobacco : Bool) (q : TreasuryDeposit) : Findings :=
  match securityBalance tobacco q with
  | none => [showIf true (.finding "Applicable certificate received" false)]
  | some (secured,short) =>
    [showIf true (.duty "Pay the certified amount from the depositor's cash or sale proceeds."),
     showIf true (.units "covered by cash and proceeds received, cents" secured),
     showIf true (.units "certified amount still uncovered, cents" short),
     showIf true (.finding "Proposed private sale permitted at the stated price" (treasuryCanSell q)),
     showIf (treasuryCanSell q && short > 0)
       (.units "residual if this additional sale closes and its full price is received, cents"
          (Int.ofNat (short-q.privatePriceCents)))]
def securityRule (tobacco : Bool) := ReviewEvidence.rule (securityTerms tobacco) treasuryExample

theorem cash_proceeds_and_unfunded :
    securityBalance true treasuryExample = some (12000,1000) ∧
    treasuryCanSell {treasuryExample with privatePriceCents := 999} = false ∧
    securityBalance true {treasuryExample with proceedsOfDepositedObligationsCents := 3000} =
      some (13000,0) ∧
    securityBalance true {treasuryExample with distributor := false} = none ∧
    securityBalance false {treasuryExample with distributor := false} = some (12000,1000) := by
  decide +kernel

def stampOnly (q : PeriodExtension) :=
  q.event == .other && q.deferredStampsOrMeterSettings && reliefDuty [.payment] q.duty

def tobaccoLimit (q : PeriodExtension) :=
  if stampOnly q then stampLimit q else extensionLimit "30185" [.report,.taxReturn,.payment] q

def tobaccoTerms (q : PeriodExtension) : Findings :=
  let limit := tobaccoLimit q
  let actual := grantBy q limit
  [showIf (q.withinThisPart && stampOnly q) (.reference "RTC §30172 deferred stamps or settings, five days for good cause."),
   showIf (q.withinThisPart && !stampOnly q) (.reference "RTC §30185 one month on good cause or three months for disaster."),
   showIf true (.finding "Statutory basis and timely request" limit.isSome),
   showIf limit.isSome (.date (limit.getD q.due)),
   showIf true (.finding "Actual grant within the applicable limit" actual.isSome),
   showIf actual.isSome (.date (actual.getD q.due)),
   showIf (actual.isSome && !stampOnly q) (.duty "RTC §30185(c) interest from the original due date to payment under §6591.5."),
   showIf (actual.isSome && !stampOnly q) (match q.paidOn.bind (monthlyAfterDue q.principalCents q.observations q.due) with
     | some n => .cents n
     | none => .missing "Interest rate observations, payment date or chargeable months.")]

def tobaccoRule := ReviewEvidence.rule tobaccoTerms requestExample

theorem different_extension_bases :
    tobaccoLimit requestExample = some ⟨2025,2,5⟩ ∧
    tobaccoLimit {requestExample with request := some ⟨2025,2,6⟩} = none ∧
    tobaccoLimit {requestExample with deferredStampsOrMeterSettings := false} = some ⟨2025,2,28⟩ ∧
    tobaccoLimit {requestExample with event := .fire} = some ⟨2025,4,30⟩ := by decide +kernel

def remittedBy (d : Date) (portions : List PaymentPortion) :=
  portionAmount (portions.filter (fun p => p.paid.any (fun a => a.valid && a.stamp ≤ d.stamp)))

def properWasteReturn (q : GenerationAccount) (due : Date) :=
  q.filed.any (fun d => d.valid && d.stamp ≤ q.asOf.stamp && d.stamp ≤ due.stamp &&
      remittedBy d q.secondInstallment * 2 == q.totalFeeCents &&
      (q.totalFeeCents == 0 || q.secondInstallment.any (fun p => p.cents > 0 && p.paid == some d))) &&
    q.filingWithSecondInstallment && q.filedWithCDTFAElectronically && q.prescribedFormAndAuthentication

def wasteReturnEvidence (q : GenerationAccount) : Findings :=
  if !generationApplies q then []
  else
    match adjustedInstallments q with
    | none => [showIf true (.missing "Fiscal year and closure dates.")]
    | some (first,second) =>
      let paid := remittedBy q.asOf (q.firstInstallment ++ q.secondInstallment)
      let usable := q.asOf.valid &&
        (q.firstInstallment ++ q.secondInstallment).all (fun p => p.paid.all Date.valid)
      let evenFee := q.totalFeeCents % 2 == 0
      [showIf true (.date first), showIf true (.date second),
       showIf (!usable) (.missing "Valid observation and remittance dates."),
       showIf (!evenFee) (.missing "CDTFA allocation of the fractional cent between installments."),
       showIf (usable && evenFee) (.finding "Timely authenticated return with the second payment" (properWasteReturn q second)),
       showIf (usable && q.asOf.stamp > second.stamp && !q.filed.any (fun d => d.valid && d.stamp ≤ q.asOf.stamp))
         (.duty "File the overdue electronic fiscal-year return with CDTFA on the prescribed form and authenticate it."),
       showIf usable (.units "fee remaining as of observation, cents" (Int.ofNat (q.totalFeeCents-paid))),
       showIf (usable && evenFee && first.stamp ≤ q.asOf.stamp)
         (.finding "First half remitted by the first deadline" (decide (2 * remittedBy first q.firstInstallment ≥ q.totalFeeCents)))]

def returnedWaste : GenerationAccount :=
  {generationExample with
    filed := some ⟨2025,2,28⟩, filingWithSecondInstallment := true,
    filedWithCDTFAElectronically := true, prescribedFormAndAuthentication := true,
    secondInstallment := [⟨10000,some ⟨2025,2,28⟩⟩]}
def wasteRule := ReviewEvidence.rule wasteReturnEvidence returnedWaste

theorem electronic_filing_and_actual_payment :
    let due : Date := ⟨2025,2,28⟩
    properWasteReturn generationExample due = false ∧
    properWasteReturn returnedWaste due = true ∧
    properWasteReturn {returnedWaste with secondInstallment := [⟨10000,none⟩]} due = false ∧
    properWasteReturn {returnedWaste with prescribedFormAndAuthentication := false} due = false ∧
    (scheduledInstallments 2022 2023).2 = ⟨2024,2,28⟩ := by decide +kernel

-- Each manifest row represents a distinct physical shipment. A barrel
-- quantity alone does not identify the vessel, truck load, drum, etc.
def unclassifiedDiesel (q : FuelShipmentCase) :=
  q.everyEntrySeparateUnit.filter fun v => divertedOrReturned v && !shipmentEnumerated "60701" v

def dieselEvidence (q : FuelShipmentCase) : Findings :=
  let unknown := unclassifiedDiesel q
  [showIf true (.units "distinct enumerated offenses under RTC §60701" (distinctShipmentCount "60701" q)),
   showIf true (.units "diverted or returned shipments lacking a §60701 unit" unknown.length),
   showIf (!unknown.isEmpty) (.missing "Use the manifest to identify each vessel, rail car, truck, truck and trailer, drum, case, or can. Count each physical unit once."),
   showIf (conspiracyToAvoid q) (.units "enumerated shipments under the separate §60702 conspiracy provision" (distinctShipmentCount "60702" q))]

def twoLoads : FuelShipmentCase :=
  {shipmentCase with everyEntrySeparateUnit := [⟨.drum,false,false,true,false,false,false,false⟩,
                                                ⟨.truck,false,false,false,true,true,false,false⟩]}

def dieselRule := ReviewEvidence.rule dieselEvidence twoLoads

theorem quantity_and_shipments :
    (unclassifiedDiesel shipmentCase).length = 1 ∧ distinctShipmentCount "60701" shipmentCase = 1 ∧
    (unclassifiedDiesel twoLoads).length = 0 ∧ distinctShipmentCount "60701" twoLoads = 2 ∧
    distinctShipmentCount "60701" {twoLoads with
      everyEntrySeparateUnit := twoLoads.everyEntrySeparateUnit.map (fun s => {s with notifiedOriginalSupplier := true})} = 1 := by
  decide +kernel
end TaxLaw.ReviewProcedure
