import TaxLaw.ReconsiderationOfExcise
import TaxLaw.TaxTransferRoutes
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

-- A portion is either paid on one date or still outstanding at valuation.
-- Split partial payments. All portions of one bill share its due date.
structure PaymentPortion where
  cents : Nat
  paid : Option Date
  deriving Repr, ToJson, FromJson
def valuedThrough (asOf : Date) (payment : Option Date) :=
  Procedure.earlier asOf payment
def daysOverdue (due asOf : Date) (completed : Option Date) :=
  civilDay (valuedThrough asOf completed) - civilDay due
def latePortions (due asOf : Date) (p : List PaymentPortion) :=
  p.filter fun x => daysOverdue due asOf x.paid > 0
def portionAmount (p : List PaymentPortion) := (p.map PaymentPortion.cents).sum
def interestOnPortions (due asOf : Date) (p : List PaymentPortion) (obs : Observations) : Option Nat := do
  guard (due.valid && asOf.valid && p.all (fun x => x.paid.all Date.valid))
  let charges ← (latePortions due asOf p).mapM fun x =>
    chargeByCycle true true (due == ElectronicExcise.monthEnd due) x.cents obs none due (valuedThrough asOf x.paid)
  return charges.sum

structure DelinquentReturn where
  periodEnds : Date
  paymentDue : Date
  filingDue : Date
  filingProvision : String
  filingRequired : Bool
  filed : Option Date
  assessedUnder : Option String
  paymentIsTaxShownOnFuelReturn : Bool
  remittingByEFT : Bool
  role : RecipientPosition
  hazardFeeUnder : String
  asOf : Date
  amounts : List PaymentPortion
  amountForPeriodCents : Nat
  priorPrepaymentsOrInstallmentsCents : Nat
  surchargeCents : Option Nat
  observations : Observations
  holidays : List Date
  deriving Repr, ToJson, FromJson
def filingSources : String → List String
  | "30281" => ["30181","30183"] | "32252" => ["32251","32251.5"] | "38451" => ["38401","38404"]
  | "40101" => ["40061"] | "41095" => ["41052","41052.1"] | "45153" => ["45151"]
  | "46154" => ["46151(a)","46152"] | "50112" => ["50109","50110"]
  | "60207" => ["60201","60201.1","60201.2","60201.3","60201.4","60202","60204","60204.5",
        "60204.6","60205","60205.5","60206","60207","60207.5","60208","60208.5","60209","60210",
        "60210.5","60211","60212"]
  | "7655" => ["7651"] | "8876" => ["8751","8755"] | "6591" => ["6451","6455"]
  | _ => []
def excludedAssessment (basis : String) (under : Option String) :=
  under.any (fun sectionId => sectionId == basis || some sectionId == missingSection basis ||
      (basis == "43201" && sectionId == "43201.01"))
def ordinaryLatePaymentDate (src : String) (q : DelinquentReturn) : Option Date := do
  if src == "7655" || src == "60207" then
    guard (q.periodEnds.valid && q.holidays.all Date.valid)
    return ← Returns.following (Procedure.monthEndAfter q.periodEnds 1) q.holidays
  return ← (some q.paymentDue).filter Date.valid
def ordinaryLateProcedure (src : String) (q : DelinquentReturn) :=
  (!q.remittingByEFT || src == "38451") && (src != "8876" || q.role == .fuelUser) &&
     (src != "50112" || q.role == .feePayer)
def missedOrdinaryReturn (src : String) (q : DelinquentReturn) :=
  let refs := filingSources src
  ordinaryLateProcedure src q && q.filingRequired && q.filingDue.valid && q.asOf.valid &&
    q.filed.all Date.valid && daysOverdue q.filingDue q.asOf q.filed > 0 &&
    (refs.isEmpty || refs.contains q.filingProvision) &&
    (src != "46154" || q.role == .feePayer) && (src != "7655" || q.role == .motorFuelSupplier) &&
    (src != "43155" || !generatingOrHandlingFee q.hazardFeeUnder q.filingDue)
def latePaymentBasis (src basis : String) (q : DelinquentReturn) : Option Nat := do
  if !ordinaryLateProcedure src q then return 0
  let fuel := src == "60207" || src == "7655"
  if (fuel && !q.paymentIsTaxShownOnFuelReturn) || (!fuel && excludedAssessment basis q.assessedUnder) then return 0
  let due ← ordinaryLatePaymentDate src q
  if src == "43155" && generatingOrHandlingFee q.hazardFeeUnder due then return 0
  guard (q.asOf.valid && q.amounts.all (fun p => p.paid.all Date.valid))
  return portionAmount (latePortions due q.asOf q.amounts)
def filingBasis (src : String) (q : DelinquentReturn) :=
  if src == "45153" then q.surchargeCents
  else if ["43155","7655","6591"].contains src then
    some (q.amountForPeriodCents - q.priorPrepaymentsOrInstallmentsCents)
  else some q.amountForPeriodCents
def returnPenalty (src : String) (q : DelinquentReturn) : Option Nat :=
  if !missedOrdinaryReturn src q then some 0
  else if src == "32252" then some 5000 else if src == "38451" then some 10000
  else (filingBasis src q).map Procedure.penaltyTen
def combinedLateCharge (src basis : String) (q : DelinquentReturn) : Option Nat := do
  guard (q.asOf.valid && (!q.filingRequired || (q.filingDue.valid && q.filed.all Date.valid)))
  let payment ← (latePaymentBasis src basis q).map Procedure.penaltyTen
  let filing ← returnPenalty src q
  if src == "32252" || src == "38451" then return max payment filing
  let limit ← if src == "43155" then some q.amountForPeriodCents else filingBasis src q
  return min (Procedure.penaltyTen limit) (payment+filing)
def delinquencyRows (src basis : String) (q : DelinquentReturn) : Plan Effect :=
  let due := ordinaryLatePaymentDate src q
  let unpaid := latePaymentBasis src basis q
  let late := unpaid.any (· > 0)
  let missing := missedOrdinaryReturn src q
  let filing := returnPenalty src q
  let interest := due.bind (fun d => interestOnPortions d q.asOf q.amounts q.observations)
  let total := combinedLateCharge src basis q
  let active := late || missing
  let rows := [
    [clause late False (Effect.instruction "Apply the payment penalty and §6591.5 interest on delinquent principal, counting any fraction of a month."),
     clause late False (.cents (Procedure.penaltyTen (unpaid.getD 0))),
     clause (late && interest.isSome) False (.cents (interest.getD 0)),
     clause (late && interest.isNone) False (.review "Verify the interest periods and published rates."),
     clause unpaid.isNone False (.review "Verify payment dates and late principal.")],
    [clause missing False (.instruction "Late or missing required return."),
     clause (missing && filing.isSome) False (.cents (filing.getD 0))],
    [clause active False (.instruction (if src == "32252" || src == "38451" then
        "Use the greater of the applicable penalties." else "Apply the combined ten-percent limit per covered obligation.")),
     clause (active && total.isSome) False (.cents (total.getD 0)),
     clause (ordinaryLateProcedure src q && total.isNone) False (.review "Check return, penalty base and dates."),
     clause (active && src == "45153") False (.review "Subdivisions (b) and (c) say surcharge. Verify against the fee in subdivision (a)."),
     clause (q.remittingByEFT && src != "38451") False (.instruction "Apply this part's EFT penalties.")]]
  let special := generatingOrHandlingFee q.hazardFeeUnder q.paymentDue ||
    (q.filingRequired && generatingOrHandlingFee q.hazardFeeUnder q.filingDue)
  ⟨src,if src == "43155" then rows ++ [directRow special "This section excludes the listed fees. Check §43155.01 and the applicable version."] else rows⟩
def defaultLateExample (src : String) : DelinquentReturn :=
  let role := if src == "8876" then RecipientPosition.fuelUser else if src == "7655" then .motorFuelSupplier else .feePayer
  ⟨⟨2025,3,31⟩,⟨2025,4,30⟩,⟨2025,4,30⟩,(filingSources src).headD "",true,none,none,true,false,role,"",
    ⟨2025,5,15⟩,[⟨10000,some ⟨2025,4,29⟩⟩,⟨30000,none⟩],50000,10000,some 50000,ordinaryObservations,[]⟩
theorem amounts_capped_or_compared :
    combinedLateCharge "32252" "32271" (defaultLateExample "32252") = some 5000 ∧
    combinedLateCharge "38451" "38411" (defaultLateExample "38451") = some 10000 ∧
    combinedLateCharge "6591" "6481" (defaultLateExample "6591") = some 4000 ∧
    combinedLateCharge "6591" "6481" {defaultLateExample "6591" with remittingByEFT := true} = some 0 ∧
    latePaymentBasis "6591" "6481" {defaultLateExample "6591" with assessedUnder := some "6511"} = some 0 :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
