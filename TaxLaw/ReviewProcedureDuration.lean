import TaxLaw.ReviewProcedureCommon
import TaxLaw.LevyOnRecurringPayments
import TaxLaw.AlternativeFuelElections
import TaxLaw.RetailImportPresumptions

namespace TaxLaw.ReviewProcedure
open Lean StateProcedureLaw
open California (Date)

-- No fixed one-year term appears in §55205. In the absence of an
-- operative termination date, bound withholding over the given ledger.
def levyRange (q : HolderLevy) : Option (Nat × Nat) := do
  guard (levyServed "55205" q && levyDates q && q.externalExpiry55205.all Date.valid)
  let cap ← q.statedDueCents
  if !atService "55205" q then return (0,0)
  let entries := q.payment :: q.otherPayments
  guard (entries.all (fun p => !qualifyingPayment p || p.due.valid))
  if q.externalExpiry55205.isSome then
    let amount := aggregateWithheld "55205" q
    return (amount,amount)
  let possible := entries.filter (fun p =>
    qualifyingPayment p && !p.inPossessionOrControlWhenServed && afterServicePayment q p &&
    q.withdrawn.all (fun d => p.due.stamp < d.stamp) &&
    q.paidInFullIncludingInterest.all (fun d => p.due.stamp < d.stamp))
  let opening := openingValue q
  return (min cap opening, min cap (opening + (possible.map LevyPaymentItem.amountCents).sum))

def levyEvidence (q : HolderLevy) : Findings :=
  match levyRange q with
  | none => [showIf true (.missing "Effective service, proper financial office, notice amount and valid ledger dates.")]
  | some (lo,hi) =>
    [showIf (lo == hi) (.cents lo),
     showIf (lo < hi) (.units "minimum from service-date assets, cents" lo),
     showIf (lo < hi) (.units "maximum including eligible later ledger entries, cents" hi),
     showIf (lo < hi) (.missing "Expiration stated on the operative levy. CDTFA's general collection manual calls for checking the specific fee program."),
     showIf (lo > 0) (.duty "Transmit the amount withheld at the time the department designates.")]

def levyExample : HolderLevy :=
  {continuingExample with externalExpiry55205 := some ⟨2026,1,6⟩}
def levyRule := ReviewEvidence.rule levyEvidence levyExample

theorem notice_and_open_levy_bounds :
    levyRange continuingExample = some (50,350) ∧
    levyRange {continuingExample with statedDueCents := some 30} = some (30,30) ∧
    levyRange levyExample = some (250,250) ∧
    levyRange {levyExample with withdrawn := some ⟨2026,1,5⟩} = some (150,150) := by decide +kernel

structure Decal where
  election : FlatFuelElection
  vehiclePaymentDue : Date
  useOn : Date
  decalForThisVehicleAffixed : Bool
  deriving Repr, ToJson, FromJson

def publicationStart (q : Decal) : Date := {q.vehiclePaymentDue with day := 1}
def publicationEnd (q : Decal) :=
  Procedure.monthEndAfter (q.election.additionalVehicleApprovedSamePeriod.getD q.vehiclePaymentDue) 11

def flatWindows (q : Decal) : Option (Bool × Bool) := do
  let e := q.election
  let fee ← flatFuelFee e
  guard (q.vehiclePaymentDue.valid && q.useOn.valid && q.vehiclePaymentDue.year == e.paymentDay.year &&
    q.vehiclePaymentDue.month == e.paymentDay.month)
  let paid := e.paidForThisVehicleCents ≥ fee
  let byLaw := flatFuelPaid q.useOn {e with confirmedCoveredFromFirstOfPaymentMonth := false}
  let byGuide := paid && (publicationStart q).stamp ≤ q.useOn.stamp &&
    q.useOn.stamp ≤ (publicationEnd q).stamp
  return (byLaw,byGuide)

def decalEvidence (q : Decal) : Findings :=
  let e := q.election
  if !flatFuelEligible e then [showIf true (.finding "Qualifying annual election" false)] else
  match flatWindows q with
  | none => [showIf true (.missing "Check use, payment and due months, and the approved multi-vehicle period.")]
  | some (statute,guide) =>
    [showIf true (.units "prorated tax for vehicle, cents" ((flatFuelFee e).getD 0)),
     showIf true (.finding "Paid period using RTC §8651.7 month-end wording" statute),
     showIf true (.finding "Paid period using the due month in CDTFA Publication 12" guide),
     showIf (statute != guide) (.conflict "The two start dates differ for this use. Compare the effective dates of the assigned vehicle permit."),
     showIf (guide && !q.decalForThisVehicleAffixed) (.duty "Affix the nontransferable decal issued for this vehicle."),
     showIf true (.date (flatPeriodEnd e))]

def fuelOct : Decal := ⟨flatExample,⟨2025,10,12⟩,⟨2025,10,31⟩,true⟩
def decalRule := ReviewEvidence.rule decalEvidence fuelOct
theorem added_vehicle_boundary :
    flatFuelFee fuelOct.election = some 3600 ∧ flatWindows fuelOct = some (true,true) ∧
    flatWindows {fuelOct with useOn := ⟨2025,10,30⟩} = some (false,true) ∧
    flatWindows {fuelOct with useOn := ⟨2026,4,1⟩} = some (false,false) ∧
    flatWindows {fuelOct with election := {flatExample with paidForThisVehicleCents := 3599}} =
      some (false,false) := by decide +kernel

structure RepairRecord where
  purchase : OutsidePurchase
  workOrderDates : Option (Date × Date)
  ownerTravelDates : Option (Date × Date)
  firstYearOutsideRegistration : Bool
  deriving Repr, ToJson, FromJson

-- Travel runs from entry to return outside. The order documents
-- possession by the repair facility within that period.
def matchedDocuments (q : RepairRecord) :=
  q.ownerTravelDates.any (fun (a,b) =>
    a.valid && b.valid && a == q.purchase.entered && some b == q.purchase.repairs.returnedOutside &&
    q.workOrderDates.any (fun (c,d) => c.valid && d.valid &&
      a.stamp ≤ c.stamp && c.stamp ≤ d.stamp && d.stamp ≤ b.stamp))

def supportedPurchase (q : RepairRecord) : OutsidePurchase :=
  {q.purchase with
    repairs := {q.purchase.repairs with datedWorkOrderAndTravelStatement := matchedDocuments q}
    documentedOutsideUseIntent := q.purchase.documentedOutsideUseIntent || q.firstYearOutsideRegistration}

def importEvidence (q : RepairRecord) : Findings :=
  let p := supportedPurchase q
  let r := amendedImport p
  let repair := SalesAct.warranty (entryFacts p)
  let subject := r == some .awaitingRebuttal || r == some .rebutted || r == some .presumed
  [showIf (r.isNone || r == some .inquire) (.missing "Applicable version, ownership, dates or facts supporting the reported disposition."),
   showIf (r.isSome && r != some .inquire) (.finding "Presumption arises before considering rebuttal evidence" subject),
   showIf subject (.finding "Documented repair-only vehicle visit of at most 30 days including travel" repair),
   showIf subject (.finding "Documentary evidence under §6248(b) tendered" p.documentedOutsideUseIntent),
   showIf (subject && (repair || p.documentedOutsideUseIntent)) (.right "Offer this documentation to controvert the presumption."),
   showIf (r == some .awaitingRebuttal) (.missing "Agency disposition of the offered evidence."),
   showIf (subject && p.departmentAcceptedRebuttal.isSome) (.finding "Agency allowed documentary rebuttal" (r == some .rebutted))]

def repairRecord : RepairRecord :=
  ⟨minorityShell,some (⟨2026,11,2⟩,⟨2026,11,29⟩),some (⟨2026,11,1⟩,⟨2026,11,30⟩),false⟩
def decidedRepairs : RepairRecord :=
  {repairRecord with purchase := {minorityShell with departmentAcceptedRebuttal := some true}}
def repairRule := ReviewEvidence.rule importEvidence decidedRepairs

theorem proof_of_repair_and_intent :
    amendedImport (supportedPurchase decidedRepairs) = some .rebutted ∧
    amendedImport (supportedPurchase {decidedRepairs with workOrderDates := none}) = none ∧
    amendedImport (supportedPurchase repairRecord) = some .awaitingRebuttal ∧
    amendedImport (supportedPurchase {repairRecord with workOrderDates := none}) = some .presumed ∧
    amendedImport (supportedPurchase {repairRecord with
      workOrderDates := none, firstYearOutsideRegistration := true}) = some .awaitingRebuttal ∧
    amendedImport (supportedPurchase {repairRecord with
      ownerTravelDates := some (⟨2026,11,1⟩,⟨2026,12,1⟩),
      purchase := {minorityShell with repairs := {minorityShell.repairs with returnedOutside := some ⟨2026,12,1⟩}}}) =
      some .presumed := by decide +kernel
end TaxLaw.ReviewProcedure
