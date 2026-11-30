import TaxLaw.SellerDefense
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Merchants
deriving instance FromJson for Status
deriving instance Repr, FromJson, ToJson for ErrorFacts, ReturnError

inductive PaymentError where
  | advance (state : ErrorFacts)
  | regular (state : ReturnError)
  | waived6476or6477 (granted : Bool) (prepaidCents : Nat) (monthlyRates : List Nat)
  | dailyInterest (claim : Change)
  | keptCollections (claim : Retained)
  deriving Repr, ToJson, FromJson

inductive LateCharge where
  | noChargeHere
  | regularSixPercent (amount : Nat)
  | negligenceWithDeficiencyPetition (amount : Nat)
  | penaltyInterest (fine interest : Nat)
  | adjustment (assessment : InterestResult)
  | fortyPercentBeforeOtherRelief (cents : Nat)
  deriving Repr, ToJson, DecidableEq

def errorRule (k : String) (q : ErrorFacts) : Option (Resolution LateCharge) :=
  let obligated := q.due6471 || q.due6471_5
  let late := match q.how with | .lateBeforeLastDay _ => true | _ => false
  let missed := match q.how with | .missedTimelyQuarter _ => true | _ => false
  let short := match q.how with | .deficiency _ => true | _ => false
  if k="6476" then
    some (.onlyWhen (q.due6471 && late) .noChargeHere (.regularSixPercent (smallFine q)))
  else if k="6477" then
    some ⟨obligated && missed,aggravated q,.noChargeHere,.regularSixPercent (smallFine q),.noChargeHere⟩
  else if k="6478" then
    some ⟨obligated && (missed || short) && q.negligenceOrIntentionalDisregard,
          q.subject6484_6485_6511_6514or6591,.noChargeHere,
          .negligenceWithDeficiencyPetition (bigFine q),.noChargeHere⟩
  else none

def lateLaw (k : String) : ProcedureRule PaymentError LateCharge
  | .advance q => errorRule k q
  | .regular q => do
    guard (k=="6591" && q.lateCentsExcludingDeterminations≤q.taxExcludingPrepayments)
    let (charge,interest) := extra q
    return .onlyWhen (!q.underEFTArticle) .noChargeHere (.penaltyInterest charge interest)
  | .waived6476or6477 granted n rates => do
    guard (k=="6592.5")
    return .onlyWhen granted .noChargeHere (.penaltyInterest 0 (dueInterest granted n rates))
  | .dailyInterest x => do
    guard (k=="6591.6")
    let a ← (assess x).toOption
    return .onlyWhen a.mustUseDaily .noChargeHere (.adjustment a)
  | .keptCollections q => do
    guard (k=="6597")
    let a ← (fine q).toOption
    return ⟨a.appliesBeforeExceptions,a.smallAmount || a.mustRelieveForCause,.noChargeHere,
            .fortyPercentBeforeOtherRelief a.remainingFortyCents,.noChargeHere⟩

theorem ordinary_excludes_negligent (q : ErrorFacts) (a b : Nat)
    (h : resolve (lateLaw "6477") (.advance q)=some (.regularSixPercent a)) :
    resolve (lateLaw "6478") (.advance q)≠some (.negligenceWithDeficiencyPetition b) := by
  simp [resolve,lateLaw,errorRule,aggravated,Resolution.result] at *
  grind

def absentAdvance (careless : Bool) :=
  PaymentError.advance ⟨true,false,.missedTimelyQuarter 3150000,careless,false⟩

theorem ninety_percent_base :
    resolve (lateLaw "6477") (absentAdvance false)=some (.regularSixPercent 189000) ∧
    resolve (lateLaw "6477") (absentAdvance true)=some .noChargeHere ∧
    resolve (lateLaw "6478") (absentAdvance true)=some (.negligenceWithDeficiencyPetition 315000) ∧
    resolve (lateLaw "6597") (.keptCollections (kept 600000 false))=some .noChargeHere ∧
    resolve (lateLaw "6597") (.keptCollections (kept 600001 false))=
       some (.fortyPercentBeforeOtherRelief 240000) := by decide +kernel

theorem charges_on_default (k : String) (x : PaymentError) (v : LateCharge) :
    resolve (lateLaw k) x=some v ↔ permits (lateLaw k) x v :=
  prescribed_effect (lateLaw k) x v
end TaxLaw.ReturnsAndCollectionLaw
