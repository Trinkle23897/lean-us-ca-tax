import TaxLaw.ReviewProcedureCommon
import TaxLaw.SeaborneCharges
import TaxLaw.AdministrativeRefundAppeals

namespace TaxLaw.ReviewProcedure
open Lean BusinessCreditsLaw
open California (Date)
open California.Statute (plusDays)

inductive CustomsBond where
  | importEntry | internationalCarrier | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure BondOrder where
  kind : CustomsBond
  computedCents : Nat
  lesserMinimumExpresslyAuthorizedDollars : Option Nat
  postedDollars : Nat
  securesThisCharge : Bool
  cbpDemanded : Bool
  deriving Repr, ToJson, FromJson

def bondMinimum (q : BondOrder) :=
  max (q.lesserMinimumExpresslyAuthorizedDollars.getD 100) ((q.computedCents+99)/100)

def bondTerms : Option BondOrder → Findings
  | none => [showIf true (.reference "IRC §4462 authorizes security regulations. Check the applicable CBP entry or carrier bond.")]
  | some b =>
    [showIf true (.units "CBP bond amount required, dollars" (bondMinimum b)),
     showIf true (.finding "Amount posted meets the monetary requirement" (decide (b.postedDollars ≥ bondMinimum b))),
     showIf (b.securesThisCharge && b.cbpDemanded && b.kind != .other)
       (.duty "Principal and surety are jointly and severally obligated on the covered demand under the CBP bond.")]

structure HarborEntry where
  shipment : HarborCargo
  event : Date
  comparablePassengerFareIfFree : Option Nat
  eligibleInformalEntry : Bool
  admittedToForeignTradeZone : Bool
  otherAssessedQuarterValue : Nat
  bond : Option BondOrder
  deriving Repr, ToJson, FromJson

def harborAssessment (q : HarborEntry) : Option Nat := do
  let c := q.shipment
  guard (q.event.valid && (!q.admittedToForeignTradeZone || (c.enteringUS && c.kind == .goods)))
  if !validPort c || !vesselCommerce c || portExempt c || c.exported then return 0
  if c.kind == .paidPassengers then
    if c.customsValueOrFare > 0 then return portBase800 c
    let price ← q.comparablePassengerFareIfFree
    return portBase800 {c with customsValueOrFare := price}
  if c.enteringUS && (!c.portAtUnloading || q.eligibleInformalEntry) then return 0
  if !c.enteringUS && c.customsValueOrFare ≤ 1000 then return 0
  return portBase800 c

def quarterlyHarbor (q : HarborEntry) :=
  !q.shipment.enteringUS || q.shipment.kind == .paidPassengers || q.admittedToForeignTradeZone

def quarterPayable (q : HarborEntry) :=
  quarterlyHarbor q && (harborAssessment q).any (fun n => n + q.otherAssessedQuarterValue > 10000)

def harborTerms (q : HarborEntry) : Findings :=
  let n := harborAssessment q
  let active := n.any (· > 0)
  let quarterly := quarterPayable q
  let payer := if q.shipment.kind == .paidPassengers then "Passenger vessel operator, once per passenger per cruise."
    else if q.admittedToForeignTradeZone then "Zone admission applicant."
    else if q.shipment.enteringUS then "Importer." else "At unloading, the domestic shipper listed on the vessel report."
  [showIf n.isNone (.missing "Check event date, merchandise admission and any prevailing passenger fare."),
   showIf n.isSome (.ratio (Int.ofNat (n.getD 0)) 800),
   showIf active (.reference payer),
   showIf (active && !quarterlyHarbor q) (.duty "Include the fee on CBP Form 7501 and pay at formal entry processing."),
   showIf (n.isSome && quarterlyHarbor q) (.finding "Quarterly assessed value exceeds $10,000" quarterly),
   showIf quarterly (.ratio (Int.ofNat (n.getD 0 + q.otherAssessedQuarterValue)) 800),
   showIf quarterly (.duty "Submit CBP Form 349 with payment electronically or by mail. CBP must receive payment within 31 days after quarter-end."),
   showIf quarterly (.date (plusDays 31 (Procedure.quarterEnd q.event))),
   showIf active (.duty "Maintain supporting records for five years from the fee calculation.")] ++ bondTerms q.bond

def carrierBond : BondOrder := ⟨.internationalCarrier,10501,none,106,true,false⟩
def harborSample : HarborEntry :=
  ⟨cargoExample,⟨2025,6,10⟩,none,false,false,3000,some carrierBond⟩
def harborRule := ReviewEvidence.rule harborTerms harborSample

theorem quarterly_minimum_and_security :
    harborAssessment harborSample = some 8000 ∧ quarterPayable harborSample = true ∧
    quarterPayable {harborSample with otherAssessedQuarterValue := 2000} = false ∧
    harborAssessment {harborSample with shipment := {cargoExample with kind := .goods, customsValueOrFare := 1000}} =
      some 0 ∧ bondMinimum carrierBond = 106 ∧
    bondMinimum {carrierBond with computedCents := 5000} = 100 := by decide +kernel

structure CustomsPetition where
  noticeMailed : Date
  filed : Date
  seizure : Bool
  statuteRuns : Option Date
  specialPeriodStated : Option Date
  extensionGrantedThrough : Option Date
  holidays : List Date
  correctFPFOffice : Bool
  duplicateOrElectronic : Bool
  beforeSale : Bool
  findingNoWillfulNegligence : Bool
  findingNoFraudOrIntentToViolate : Bool
  mitigatingCircumstancesFound : Bool
  officerOrAttorneyReportsFactsRecoveryProspectsAndTerms : Bool
  treasuryGeneralCounselRecommends : Bool
  deriving Repr, ToJson, FromJson

def petitionWindow (x : CustomsPetition) : Option Date := do
  let start := x.noticeMailed
  guard (start.valid && x.filed.valid && x.holidays.all Date.valid)
  let ordinary := plusDays (if x.seizure then 30 else 60) start
  let endDay ← match x.specialPeriodStated with
    | none => some ordinary
    | some d => do
      let stop ← x.statuteRuns
      guard (d.valid && stop.valid && start.stamp ≤ stop.stamp && stop.stamp < (plusDays 180 start).stamp)
      let earliest ← (List.range 7).foldlM (fun day _ => Returns.following (plusDays 1 day) x.holidays) start
      guard (earliest.stamp ≤ d.stamp)
      pure d
  let extension := x.extensionGrantedThrough.getD endDay
  guard (extension.valid && extension.stamp ≥ endDay.stamp)
  return extension

def mitigationAuthority (x : CustomsPetition) : Option Bool := do
  let last ← petitionWindow x
  return x.correctFPFOffice && x.duplicateOrElectronic && x.beforeSale &&
    x.noticeMailed.stamp ≤ x.filed.stamp && x.filed.stamp ≤ last.stamp &&
    (x.findingNoWillfulNegligence || x.findingNoFraudOrIntentToViolate || x.mitigatingCircumstancesFound)

def petitionTerms (x : CustomsPetition) : Findings :=
  let mayAct := mitigationAuthority x
  [showDate (petitionWindow x) "Check notice, shortened limitations period, holidays and any extension.",
   showIf mayAct.isSome (.finding "Timely petition and finding for discretionary remission or mitigation" (mayAct == some true)),
   showIf (mayAct == some true) (.right "Customs may remit or mitigate on appropriate terms under 19 USC §1618."),
   showIf (x.officerOrAttorneyReportsFactsRecoveryProspectsAndTerms && x.treasuryGeneralCounselRecommends)
     (.right "Treasury may compromise this customs claim under 19 USC §1617.")]

def penaltyPetition : CustomsPetition :=
  ⟨⟨2025,4,1⟩,⟨2025,5,30⟩,false,none,none,none,[],true,true,true,false,false,true,true,false⟩
def customsRule := ReviewEvidence.rule petitionTerms penaltyPetition
theorem petition_and_grounds :
    mitigationAuthority penaltyPetition = some true ∧
    mitigationAuthority {penaltyPetition with seizure := true} = some false ∧
    mitigationAuthority {penaltyPetition with mitigatingCircumstancesFound := false} = some false ∧
    petitionWindow {penaltyPetition with
      statuteRuns := some ⟨2025,6,1⟩, specialPeriodStated := some ⟨2025,4,8⟩} = none := by decide +kernel
end TaxLaw.ReviewProcedure
